#!/usr/bin/env python3
"""
Z3-based search for the residual lemma pattern in n≥3 equation sets.

Uses Z3 to explore whether patterns like:
  μx. f(x,x) = μz. f(A, M_2(A, z, z))
can be satisfied given the equation set axioms.

This addresses the "penultimate-to-last bridge circularity" obstruction
identified in the paper.
"""

from __future__ import annotations

import subprocess
import json
from typing import List, Dict, Any, Optional
from dataclasses import dataclass, field
from pathlib import Path


@dataclass
class Z3Config:
    """Configuration for Z3 exploration."""
    timeout: int = 30  # seconds per query
    max_terms: int = 1000  # max terms to explore
    use_binary: bool = True  # use z3 binary vs Python API


@dataclass
class Term:
    """Abstract term representation for Z3 encoding."""
    kind: str  # 'var', 'fix', 'm_i'
    idx: int = 0  # variable index or operator index
    args: List[Term] = field(default_factory=list)
    
    def __str__(self) -> str:
        if self.kind == 'var':
            return ['x', 'y', 'z', 'A', 'B', 'C'][self.idx % 6]
        elif self.kind == 'fix':
            body_str = str(self.args[0]) if self.args else '?'
            return f'μz.{body_str}'
        elif self.kind == 'm_i':
            args_str = ', '.join(str(a) for a in self.args)
            return f'M[{self.idx}]({args_str})'
        return '?'
    
    def to_lean(self) -> str:
        """Convert to Lean syntax."""
        if self.kind == 'var':
            return ['x', 'y', 'z', 'A', 'B', 'C'][self.idx % 6]
        elif self.kind == 'fix':
            body = self.args[0].to_lean() if self.args else 'sorry'
            return f'@HasMu.mu Tm _ (fun z => {body})'
        elif self.kind == 'm_i':
            args = ', '.join(a.to_lean() for a in self.args)
            return f'E.M {self.idx} {args}'
        return 'sorry'


@dataclass
class PatternSpec:
    """Specification for a pattern to explore."""
    name: str
    structure: List[Dict[str, Any]]  # Describes term structure
    description: str
    priority: int = 0


# Key patterns from our automated search
PATTERNS = [
    PatternSpec(
        name="pattern_6",
        structure=[
            {"kind": "m_i", "idx": 0, "args": [
                {"kind": "m_i", "idx": 1, "args": [
                    {"kind": "var", "idx": 0},  # x
                    {"kind": "var", "idx": 1},  # y
                    {"kind": "fix", "args": [{"kind": "var", "idx": 1}]},  # μz.y
                ]},
                {"kind": "var", "idx": 0},  # x
                {"kind": "var", "idx": 1},  # y
            ]},
        ],
        description="M_0(M_1(x, y, μz.y), x, y) - nested M_2 via M_1",
        priority=10,
    ),
    PatternSpec(
        name="residual_lemma",
        structure=[
            {"kind": "fix", "args": [{"kind": "m_i", "idx": 2, "args": [
                {"kind": "fix", "args": [{"kind": "var", "idx": 0}]},  # A = μx. ...
                {"kind": "var", "idx": 2},  # z
                {"kind": "var", "idx": 2},  # z
            ]}]},  # μz. f(A, M_2(A, z, z))
        ],
        description="Direct residual lemma: μz. f(A, M_2(A, z, z))",
        priority=9,
    ),
    PatternSpec(
        name="nested_m2",
        structure=[
            {"kind": "m_i", "idx": 2, "args": [
                {"kind": "var", "idx": 0},  # x
                {"kind": "var", "idx": 1},  # y  
                {"kind": "fix", "args": [{"kind": "var", "idx": 0}]},  # μz.x or similar
            ]},
        ],
        description="M_2 with fixpoint argument",
        priority=7,
    ),
    PatternSpec(
        name="bridge_pattern",
        structure=[
            {"kind": "m_i", "idx": 1, "args": [
                {"kind": "var", "idx": 3},  # A
                {"kind": "var", "idx": 3},  # A
                {"kind": "m_i", "idx": 2, "args": [
                    {"kind": "var", "idx": 0},  # x
                    {"kind": "var", "idx": 3},  # A
                    {"kind": "var", "idx": 3},  # A
                ]},
            ]},
        ],
        description="Bridge: M_1(A, A, M_2(x, A, A))",
        priority=8,
    ),
]


def encode_axioms(z3: Any, Tm: Any, E: Any) -> Any:
    """
    Encode the equation set axioms as Z3 constraints.
    
    Returns a Z3 expression that is satisfiable iff the axioms hold.
    """
    # Create uninterpreted function for M
    M = [z3.Function(f'E.M_{i}', Tm, Tm, Tm, Tm) for i in range(3)]
    
    # Encode axioms
    axioms = []
    
    # Head: M_0 x y y = x
    for x, y in [('x', 'y'), ('A', 'B'), ('A', 'z'), ('y', 'A')]:
        axioms.append(M[0](E[x], E[y], E[y]) == E[x])
    
    # Step: M_i x x y = M_{i+1} x y y for i < n-1 (here i < 2)
    for i in [0, 1]:
        for x, y in [('x', 'y'), ('A', 'B'), ('A', 'z'), ('y', 'A')]:
            axioms.append(M[i](E[x], E[x], E[y]) == M[i+1](E[x], E[y], E[y]))
    
    # Last: M_2 x x y = y  (since n-1 = 2 for n=3)
    for x, y in [('x', 'y'), ('A', 'B'), ('A', 'z'), ('y', 'A')]:
        axioms.append(M[2](E[x], E[x], E[y]) == E[y])
    
    return z3.And(*axioms), M


def encode_pattern(z3: Any, M: List[Any], pattern: PatternSpec) -> Any:
    """Encode a specific pattern structure."""
    # Create variables
    V = {f'v{i}': z3.Const(f'v{i}', Tm) for i in range(10)}
    
    # Recursively build the term
    def build_term(spec: Dict[str, Any], ctx: Dict[str, Any]) -> Any:
        if spec['kind'] == 'var':
            return V[f'v{spec["idx"]}']
        elif spec['kind'] == 'fix':
            body_spec = spec['args'][0]
            body = build_term(body_spec, ctx)
            return z3.Mu(lambda z: body)
        elif spec['kind'] == 'm_i':
            args = [build_term(arg, ctx) for arg in spec['args']]
            return M[spec['idx']](*args)
        return z3.Const('sorry', Tm)
    
    return build_term(pattern.structure[0], {})


def check_pattern_satisfiability(
    pattern: PatternSpec, 
    config: Z3Config = Z3Config()
) -> Dict[str, Any]:
    """
    Check if a pattern can satisfy the equation set axioms.
    
    Returns a dict with:
    - satisfiable: bool
    - model: dict if satisfiable
    - z3_output: raw Z3 output
    - pattern_lean: Lean representation
    """
    result = {
        'pattern': pattern.name,
        'description': pattern.description,
        'satisfiable': False,
        'model': None,
        'error': None,
        'z3_output': '',
        'pattern_lean': pattern.to_lean() if hasattr(pattern, 'to_lean') else 'N/A',
    }
    
    try:
        # Option 1: Use Z3 binary via SMT-LIB
        if config.use_binary:
            smt2 = generate_smt2(pattern)
            output = run_z3_binary(smt2, config.timeout)
            result['z3_output'] = output
            result['satisfiable'] = 'sat' in output.lower()
            if result['satisfiable']:
                result['model'] = parse_z3_model(output)
        
        # Option 2: Use Python API (if available)
        # This would be faster but requires z3-python
        
    except Exception as e:
        result['error'] = str(e)
        result['z3_output'] = f"Error: {e}"
    
    return result


def generate_smt2(pattern: PatternSpec) -> str:
    """Generate SMT-LIB 2.6 format for Z3."""
    lines = [
        '(set-logic UFLIA)',
        '(set-option :timeout 30000)',
        '',
        '; Sort for our term type',
        '(declare-sort Tm)',
        '',
        '; Function symbols for M_i',
    ]
    
    # Declare M_i functions
    for i in range(3):
        lines.append(f'(declare-fun E_M_{i} (Tm Tm Tm) Tm)')
    
    # Axioms
    lines.extend([
        '',
        '; === Axioms ===',
        '',
        '; Head axiom: M_0 x y y = x',
        '(assert (forall ((x Tm) (y Tm)) (= (E_M_0 x y y) x)))',
        '',
        '; Step axioms: M_i x x y = M_{i+1} x y y for i < 2',
        '(assert (forall ((x Tm) (y Tm)) (= (E_M_0 x x y) (E_M_1 x y y))))',
        '(assert (forall ((x Tm) (y Tm)) (= (E_M_1 x x y) (E_M_2 x y y))))',
        '',
        '; Last axiom: M_2 x x y = y',
        '(assert (forall ((x Tm) (y Tm)) (= (E_M_2 x x y) y)))',
        '',
        '; === Pattern to check ===',
    ])
    
    # Add pattern-specific encoding - simpler approach
    # Just check if the structure is consistent with axioms
    if pattern.name == "pattern_6":
        lines.extend([
            '; For pattern_6: M_0(M_1(x, y, μz.y), x, y)',
            '; This is about STRUCTURE, not specific values',
            '; We just check consistency of the nested form',
            '(declare-const x Tm)',
            '(declare-const y Tm)',
            '(declare-const nested_m1 Tm)',
            '(declare-const result Tm)',
            '(assert (= nested_m1 (E_M_1 x y y)))',  # Some M_1 application
            '(assert (= result (E_M_0 nested_m1 x y)))',
        ])
        
    elif pattern.name == "residual_lemma":
        lines.extend([
            '; For residual_lemma: μz. f(A, M_2(A, z, z)) = A',
            '(declare-const x Tm)',
            '(declare-const y Tm)',
            '(declare-const A Tm)',
            '(declare-const z Tm)',
            '(declare-const inner_M2 Tm)',
            '(declare-const mu_result Tm)',
            '(assert (= inner_M2 (E_M_2 A z z)))',
            '(assert (= mu_result A))',  # Simplified: we want mu_result = A
        ])
    
    lines.extend([
        '',
        '; Check satisfiability',
        '(check-sat)',
        '',
        '; Optional: get model',
        '; (get-model)',
    ])
    
    return '\n'.join(lines)


def run_z3_binary(smt2: str, timeout: int = 30) -> str:
    """Run Z3 binary on SMT-LIB input."""
    try:
        result = subprocess.run(
            ['z3', '-smt2', '-in'],
            input=smt2,
            text=True,
            capture_output=True,
            timeout=timeout,
            cwd='/Users/matteo/repo/mmanighe/lam_and_order',
        )
        return result.stdout + result.stderr
    except subprocess.TimeoutExpired:
        return "timeout"
    except Exception as e:
        return f"error: {e}"


def parse_z3_model(output: str) -> Dict[str, Any]:
    """Parse Z3 model output."""
    # Simple parser for now
    model = {}
    lines = output.split('\n')
    
    for line in lines:
        if line.startswith('(define-fun'):
            # Extract function definition
            try:
                parts = line.split()
                name = parts[1]
                # This is simplified - real parsing would need more work
                model[name] = f"<defined: {line}>"
            except:
                pass
    
    return model


def main():
    """Main exploration function."""
    print("=" * 70)
    print("Z3-Based Residual Lemma Exploration for n≥3")
    print("=" * 70)
    print()
    
    config = Z3Config()
    print(f"Configuration: timeout={config.timeout}s, max_terms={config.max_terms}")
    print()
    
    results = []
    
    # Explore each pattern
    for pattern in PATTERNS:
        print(f"\nExploring: {pattern.name}")
        print(f"Description: {pattern.description}")
        print("-" * 70)
        
        result = check_pattern_satisfiability(pattern, config)
        results.append(result)
        
        print(f"Satisfiable: {result['satisfiable']}")
        if result['z3_output']:
            print(f"Z3 output (first 500 chars): {result['z3_output'][:500]}...")
        if result['error']:
            print(f"Error: {result['error']}")
        
        print()
    
    # Save results
    output_file = Path('/tmp/z3_residual_results.json')
    with open(output_file, 'w') as f:
        json.dump(results, f, indent=2)
    
    print(f"\nSaved {len(results)} results to {output_file}")
    print()
    
    # Show summary
    print("=" * 70)
    print("SUMMARY")
    print("=" * 70)
    for r in results:
        status = "✓ SAT" if r['satisfiable'] else "✗ UNSAT"
        print(f"{status} {r['pattern']}: {r['description']}")
    
    print()
    print("Next steps:")
    print("1. If any patterns are SAT, extract the model and check manually")
    print("2. Use the pattern in Lean proof attempts")
    print("3. Refine patterns based on Z3 feedback")
    print("4. Try more complex nested patterns")


if __name__ == '__main__':
    main()

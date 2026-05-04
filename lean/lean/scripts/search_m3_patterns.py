#!/usr/bin/env python3
"""
Automated search for nested M_i patterns that could break the circularity
for equation sets of order n ≥ 3.

This explores patterns like M_i(M_j(...), M_j(...), ...) that haven't
been tried in the paper's attempts.
"""

import itertools
from typing import List, Dict, Optional, Tuple
from dataclasses import dataclass
from enum import Enum
import json
import sys
import time

# =============================================================================
# Term representation for the search
# =============================================================================

class TermType(Enum):
    """Types of terms we can generate"""
    VAR = "var"        # A variable (x, y, z, A, B, etc.)
    FIX = "fix"        # A fixpoint μz. ...
    OP = "op"          # Operator application M_i x y z

@dataclass
class Term:
    """Represents a term in our calculus"""
    type: TermType
    # For VAR: which variable (0=x, 1=y, 2=z, 3=A, 4=B, 5=C, ...)
    var_idx: int = 0
    # For FIX: the body term (as a Term)
    body: Optional['Term'] = None
    # For OP: which operator and arguments
    op_idx: int = 0
    op_args: List['Term'] = None
    
    def __post_init__(self):
        if self.op_args is None:
            self.op_args = []
    
    def __str__(self):
        if self.type == TermType.VAR:
            return ["x", "y", "z", "A", "B", "C", "D"][self.var_idx % 7]
        elif self.type == TermType.FIX:
            return f"μz.{self.body}"
        elif self.type == TermType.OP:
            args_str = ", ".join(str(arg) for arg in self.op_args)
            return f"M[{self.op_idx}]({args_str})"
        return "?"
    
    def to_dict(self):
        return {
            "type": self.type.value,
            "var_idx": self.var_idx,
            "body": self.body.to_dict() if self.body else None,
            "op_idx": self.op_idx,
            "op_args": [arg.to_dict() for arg in self.op_args]
        }


def generate_patterns(max_depth: int = 4) -> List[Term]:
    """
    Generate term patterns focusing on nested M_i applications.
    """
    patterns = []
    
    # Level 0: Variables
    vars = [Term(TermType.VAR, i) for i in range(6)]  # x, y, z, A, B, C
    patterns.extend(vars)
    
    for depth in range(1, max_depth + 1):
        new_patterns = []
        
        # Pattern: Fixpoints
        for v in vars:
            new_patterns.append(Term(TermType.FIX, body=random_pattern(patterns)))
        
        # Pattern: M_i with various argument combinations including nested ones
        for op_idx in range(3):  # M_0, M_1, M_2
            # Most importantly: M_i with NESTED M_j inside
            nested_mj = Term(TermType.OP, op_idx=1, op_args=[vars[0], vars[1], random_pattern(patterns)])
            new_patterns.append(Term(TermType.OP, op_idx=op_idx, op_args=[nested_mj, vars[0], vars[1]]))
            
            # M_i with result of fixpoint
            fix_val = Term(TermType.FIX, body=vars[1])
            new_patterns.append(Term(TermType.OP, op_idx=op_idx, op_args=[fix_val, vars[0], vars[1]]))
            
            # M_i with multiple nested calls
            nested1 = Term(TermType.OP, op_idx=0, op_args=[vars[0], vars[1], vars[2]])
            nested2 = Term(TermType.OP, op_idx=1, op_args=[vars[0], vars[1], vars[2]])
            new_patterns.append(Term(TermType.OP, op_idx=op_idx, op_args=[nested1, nested2, random_pattern(patterns)]))
        
        # Pattern: M_i(M_i(...)) - doubly nested
        m0_x_y_z = Term(TermType.OP, op_idx=0, op_args=[vars[0], vars[1], vars[2]])
        new_patterns.append(Term(TermType.OP, op_idx=0, op_args=[m0_x_y_z, vars[0], vars[1]]))
        
        patterns.extend(new_patterns)
    
    return patterns


def random_pattern(patterns: List[Term]) -> Term:
    """Pick a random existing pattern"""
    if not patterns:
        return Term(TermType.VAR, 0)
    return patterns[hash(str(time.time())) % len(patterns)]


def contains_nested_mi(t: Term, depth: int = 0, max_depth: int = 2) -> bool:
    """Check if term contains nested M_i applications"""
    if t.type == TermType.OP:
        if depth >= 1:
            return True
        for arg in t.op_args:
            if contains_nested_mi(arg, depth + 1, max_depth):
                return True
    return False


def count_ops(t: Term) -> int:
    """Count how many M_i operators are used"""
    count = 0
    if t.type == TermType.OP:
        count = 1
    for arg in t.op_args:
        count += count_ops(arg)
    return count


def to_lean_expression(t: Term) -> str:
    """Convert to Lean syntax"""
    if t.type == TermType.VAR:
        return ["x", "y", "z", "A", "B", "C"][t.var_idx % 6]
    elif t.type == TermType.FIX:
        return f"@HasMu.mu Tm _ (fun z => {to_lean_expression(t.body)})"
    elif t.type == TermType.OP:
        args = ", ".join(to_lean_expression(arg) for arg in t.op_args)
        return f"E.M {t.op_idx} {args}"
    return "sorry"


# =============================================================================
# Search and analyze
# =============================================================================

def analyze_pattern(t: Term, n: int = 3):
    """Analyze a pattern for the residual property"""
    result = {
        "term": to_lean_expression(t),
        "has_nested": contains_nested_mi(t),
        "num_ops": count_ops(t),
        "uses_m2": any(
            arg.type == TermType.OP and arg.op_idx == 2 
            for arg in t.op_args if t.type == TermType.OP
        ) or any(
            inner.type == TermType.OP and inner.op_idx == 2 and t.type == TermType.OP
            for arg in t.op_args
            for inner in (arg.op_args if arg.type == TermType.OP else [])
        )
    }
    return result


def main():
    print("=" * 70)
    print("Searching for Nested M_i Patterns (n≥3)")
    print("=" * 70)
    print()
    
    # Search parameters
    MAX_DEPTH = 4
    NUM_PATTERNS = 50
    
    print(f"Generating {NUM_PATTERNS} patterns with max_depth={MAX_DEPTH}")
    print()
    
    # Generate patterns
    patterns = generate_patterns(max_depth=MAX_DEPTH)
    
    print(f"Generated {len(patterns)} patterns")
    print()
    print("Top patterns with nested M_i applications:")
    print("-" * 70)
    
    # Analyze and score
    interesting = []
    for i, p in enumerate(patterns):
        if count_ops(p) >= 2 or "M[2]" in str(p):
            analysis = analyze_pattern(p)
            if analysis["has_nested"]:
                interesting.append((p, analysis))
    
    # Sort by number of operators (prioritize more complex nesting)
    interesting.sort(key=lambda x: x[1]["num_ops"], reverse=True)
    
    results = []
    for i, (p, analysis) in enumerate(interesting[:15]):
        print(f"#{i+1}. {p}")
        print(f"   Uses M_2: {analysis['uses_m2']}, Nested: {analysis['has_nested']}, #Ops: {analysis['num_ops']}")
        
        lean_expr = to_lean_expression(p)
        results.append({
            "index": i+1,
            "pattern": str(p),
            "lean_form": lean_expr,
            "num_ops": analysis["num_ops"],
            "uses_m2": analysis["uses_m2"]
        })
        print()
    
    # Save results
    with open("/tmp/m3_patterns.json", "w") as f:
        json.dump(results, f, indent=2)
    
    print(f"Saved {len(results)} interesting patterns to /tmp/m3_patterns.json")
    print()
    
    # Suggest next steps
    print("Suggested next steps:")
    print("1. Examine patterns that use M_2 with nested M_0 or M_1")
    print("2. Try instantiating the residual lemma patterns")
    print("3. Explore if any pattern satisfies the bridge operator properties")
    print()
    print(f"Example Lean usage:")
    if results:
        ex = results[0]
        print(f"   let pattern := {ex['lean_form']}")
        print("   -- Check if this satisfies bridge property 1 or 2")


if __name__ == "__main__":
    main()

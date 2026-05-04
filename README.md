# Lambda calculus and order incompleteness

This repository contains various tools for studying the problem of order
incompleteness of the lambda calculus.  The problem of order incompleteness
amounts to studying whether some sets of equations (Mal'cev condition) are
consistent with the theory of the lambda calculus.

### lambda-machine 

This repository contains a prototype proof search engine programmed in lambda
prolog, that can check interactively or non interactively whether a given set
of equations and terms in the untyped lambda calculus is inconsistent.  It is
currently only partially complete: much stronger rewriting tools are needed to
advance to interesting proofs.

### notes

This is a folder for various notes left by AI agents, capturing their attempts
and all the accumulated insights.

### sources

TeX sources for relevant papers
- `n_sottrattivita` : a paper showing that n-substractivity (that is,
  permutability where one of the elements is the null elements) is coherent
  with the lambda calculus.

### paper

A final report, aimed at human consumption, describing the problem and the
results obtained.

### theories

A formalization of the incoherence of 2-permutability (Mal'cev set of order 1)
and 3-permutability (Mal'cev set of order 2) in the Rocq proof assistant. Human
made with AI assistance.
In addition, various incomplete, AI-generated attempts at proving inconsistency
of 4-permutability and 5-permutability are present.

### lean

Currently empty: lean formalizations.

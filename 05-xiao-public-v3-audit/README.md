# Appendix: a matrix calculation in Xiao's public v3

This is a separate check of [arXiv:2412.16740v3](https://arxiv.org/abs/2412.16740v3). [Ryan, p. 11](https://hexagonmath.org/pdf/2612.01741v1#page=11) also notes the sign discrepancy and parameter interchange. [Xiao's MathOverflow answer](https://mathoverflow.net/questions/503460/great-theorems-with-elementary-statements-2026-onward/503476#503476) reports an alternative argument by Adam Logan. The discussion here is restricted to the displayed argument in v3, not that alternative or the truth of the proposition itself.

1. [Overview](00-READ-FIRST.md)
2. [Matrix dependencies](independent-matrix-audit.md)
3. [Transfer equations](README-proof-audit.md)
4. [Positive defects and inverse calculation](positive-defect-and-inverse.md)

From the repository root, with SymPy installed:

~~~sh
cd 05-xiao-public-v3-audit/replay
python xiao-v3-exact-matrix-dependency-control.py
python xiao-original-transfers-check-v77.py --controls
python xiao-folded-positive-defects-and-cofactor-inverse-replay-v79.py
~~~

Compare the last line of the second command with [the two rational controls](replay/xiao-two-literal-rational-controls-v77.json). Rational data are used to test algebraic implications, not as integer counterexamples.

# Integer Büchi quintuples: the $T_3(216)$ argument

The claim concerns all nonconsecutive integer windows in the [original convention](../README.md). No sign, distinctness, extension, or support assumption is added. The 22-slot calculation gives 216; the 18-slot calculation is included for comparison. Earlier numerical thresholds in supporting notes are **not** used as bounds at the new height.

1. [Main argument](main.md) and [checks and scope](checks.md). The height input is an inequality for short relations, not a previous upper bound for windows.
2. [Contact and generic lift](contact22.md), [weighted intersection](nef.md). For the underlying methods see [pair count](round7/round6/previous/baseline/prior/pairs.md), [flow](round7/round6/flow.md), [support](round7/round6/previous/amp.md), [lift](round7/round6/lift.md), and [vertical projection](round7/round6/previous/projected-curve.md).
3. [Prime criterion](round7/round6/previous/baseline/prior/criterion_budget.md), [discrepancies](round7/round6/previous/baseline/prior/null-transfer.md), [moments](round7/round6/shift.md) and [final projection](round7/round6/previous/baseline/components.md).

## Height input

Use [projection §§1–2](round7/round6/previous/baseline/prior/moving_avoidance.md) with the [original surface](../03-explicit-bound/v30.md) and [boundary lemmas](../02-boundary/). For the replacements after projection read:

- [Genus and orbit split](height/T3-project11-large-genus-and-one-physical-infinity-orbit.md) and [rational branch](height/T3-rational-physical-boundary-parametrization-and-832-elliptic-residue.md).
- [Integral cubic](height/T3-fixed-elliptic-residual-integral-cubic-explicit-puiseux-height.md), [good primes](height/good-primes.md), [marked cover](height/T3-small-field-elliptic-hyperbolic-cover-conjugate-branch-descent.md), and [rational descent](height/T3-rational-elliptic-compositum-linear-degree-common-trace-height.md).
- [Combination of height estimates](height/T3-rational-elliptic-residual-shifted-461-311-284-hypotheses.md). Use its last degree parameter as $M$ in the new proof, **not** as the new degree in $S$.

Supporting notes are excerpts from earlier arguments. Their notation, historical thresholds and references to alternative routes are local to those notes. For this deduction the parameter choices in main.md and contact22.md take precedence.

## Replay

From the repository root, with Python 3.10+ (standard library, assertions enabled):

```sh
python 07-global-bound-update/budget.py
```

Compare [expected output](budget-output.txt). This recomputes the contact integral bounds, size tests and logarithmic ceilings; it neither enumerates windows nor verifies geometric lemmas.

# one-pair-two-outer-residue-cover

Dependency-free JavaScript for exact congruence-class coverage at four moduli in a uniform complete period. The first pair may share an extra factor; the other two normalized moduli are independent of both the pair and one another. Returns an optimal compact witness without scanning the period or its classes.

```js
const { maxOnePairTwoOuterCoverage, expandOnePairTwoOuterWitness } =
  require('one-pair-two-outer-residue-cover');
const x = maxOnePairTwoOuterCoverage([8, 12, 10, 14], [5, 4, 1, 2]);
// x.covered === 800n, x.M === 840n, x.uncoveredInLeastPeriod === 40n.
const phases = expandOnePairTwoOuterWitness(x);
// The phases are [modulus, residue] BigInt pairs.
```

## Applicability and quotas

Provide four distinct positive moduli `[a,b,c,d]` and four nonnegative phase budgets as BigInt or safe integer Number. Write `a=g*h*A`, `b=g*h*B`, `c=g*C`, `d=g*D`, with common gcd `g`, `gcd(A,B)=1`, `gcd(C,D)=1`, and `gcd(C*D,h*A*B)=1`. Arrange the extra-overlap pair first; `h=1` is allowed. Other three- and four-way overlap structures, weighted targets and truncated periods are outside this model.

`maxOnePairTwoOuterCoverage(moduli, budgets, options?)` returns exact BigInt coverage in `period`, a positive multiple of the least period `M=g*h*A*B*C*D` (default `M`). Set `mode: 'exact'` to require every budget count or omit it for `'atMost'`. The default `distinct: true` rejects exact counts above the modulus. `distinct: false` allows exact counts to be padded with repeated phases; repetitions add no coverage. Local distinctness does not prohibit classes from different moduli from overlapping.

The result reports a compact `plan` of whole runs and optional partial block labels; `comparison` shows the exact deficits for each feasible outer layout. `expandOnePairTwoOuterWitness(result, maxOutput?)` reconstructs phases from validated input data with a default limit of 100,000 pairs. It throws on oversized expansion rather than iterating through the modulus.

## Calculation and near-cover bounds

Each class modulo `g` contains `h` inner grids for the first pair and two independent outer coordinates of sizes `C,D`. Write the effective budgets as `uA+r`, `vB+s`, `xC+t`, `yD+w`. There is an optimum with those numbers of full inner or outer blocks plus one remainder per axis. A full cover is possible exactly when `h*(x+y)+u+v >= g*h`.

Otherwise let `R=h*(g-x-y)-u-v`, the number of live inner blocks. Compare whether the two outer partials share a class or use separate classes. In either layout, put live blocks in the cheapest available layer weights. The two inner partials then compare sharing the heaviest live block with using the two heaviest live blocks separately. This is a finite closed calculation, not a search over the period or the budgets.

`deficitLowerBound` is `R*(A-r)*(B-s)*(C-t)*(D-w)` in the least period. It is exact when `R=1`. If both outer partials are positive and separate classes are available, sharing is strictly preferable for `R<=h`, while separation wins by `h*A*B*t*w` for `R>=2*h+2`. In the intermediate interval `h+2<=R<=2*h`, let `alpha=max(t/C,w/D)`; separation wins iff `R-h > h*(1-alpha)+r/A+s/B`, with equality impossible under the coprimality hypothesis. The library computes all cases with integer operations.

The CommonJS library performs no file, network, or process operations. Its included `node:test` suite uses literal phase-mask unions and unrestricted integer-occupancy oracles, as well as exact quotas, very large BigInt periods, and all strict layout regimes. No external dependencies.

MIT licensed.

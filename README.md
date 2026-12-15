# The Regular Algorithmic Capacity of the Binary Perceptron

Numerical verification for Theorem 1 of the paper by Dong Zhang and Hao Sun.

The two programs verify the finite inequalities used to prove
$0.7624006147 \leq \alpha_{\mathrm{reg}} < 0.7624262932$.
Appendix C gives the feasible construction. Appendices D and E give
the martingale test and the error estimates for the quadratures.
Both programs use fixed integer data. No parameter search, random seed,
network connection or external data set is needed to run the checks.

## Lean proofs

The [Lean library](lean/README.md) checks selected parts of the paper,
including the stationary profile, alternating initialization, the single
transition argument, finite-grid retiming and the deterministic parts
of the joint spectral inequality. Its proof guide lists the
hypotheses and the results that remain to be formalized. The two numerical
checks below run independently of Lean.

## Run both checks

Start in the directory containing this README. In the paper source archive
this is `anc/`. In the companion repository it is the root directory.
The recorded runs used CPython 3.13.1 and python-flint 0.9.0.
Use a virtual environment and keep Python assertions enabled. Both programs
stop if `-O`, `-OO` or `PYTHONOPTIMIZE` disables assertions.

```sh
python -m pip install -r requirements.txt
python -B verify_lower.py
python -B verify_upper.py
```

Each check must finish with exit status zero and a final `PASS` line.
See [the lower run](results/lower.txt) and [the upper run](results/upper.txt)
for the recorded output. The upper check can take several minutes.

The programs use exact rational operations and 192-bit Arb balls.
In an expression such as `[x +/- r]`, the computed quantity lies within
radius `r` of `x`. The programs compare the enclosures directly, before
rounding for display. Floating-point estimates used to select quadrature
ranges or mesh widths are checked with Arb wherever the proof requires
a bound. A lower sum of nonnegative terms may omit terms.

## Input tables

| File | Mathematical role | Integer encoding |
| --- | --- | --- |
| [initialization.json](data/initialization.json) | Initial laws on 920 column cells and 1,784 row cells | Divide the grids `x,y` and masses `m,n` by `den` ($10^{22}$). The reserve is in millionths. |
| [continuation.json](data/continuation.json) | Column and row controls, exit rule and stationary majorant | Divide `path,rows` by the same denominator and `tau,switch` by $10^3$. The exit spacing is an integer. |
| [upper_bound.json](data/upper_bound.json) | Initial residual time, ratios and 173 positive slopes | Divide `r,ratios,A` by `scale` ($10^{13}$). Recover the slopes as $m_j=A_j/r$. |

In the continuation table, the time array includes each midpoint.
The column controls are cubic and the row controls are quadratic up to
the switch at $T=17$. The `stationary` object gives the grid origin and
spacing in thousandths. Divide `volatility` by $10^7$ and `coefficients`
by $10^{15}$ before reconstructing the quintics as in Appendix C.

## Reading the lower check

1. The initialization ratio $c^2/E_\Delta$ exceeds $0.76240061478$.
   The stability ratio $J_fD_S/E_\Delta$ is below $0.99999899991$.
   These two comparisons verify the initial laws.
2. The stationary check verifies 2,040 differential coefficients with
   exact fractions. The exit allowance is below $5.53\times10^{-8}$.
3. At the fixed density $0.7624006147$, the program checks all seven
   degree-six coefficients on each of 122 half-intervals and then the
   constant tail. The normalized slack exceeds $3.69\times10^{-7}$
   before the switch and $0.001436$ from the switch onward.
   These comparisons complete the feasibility check.

## Reading the upper check

At $a=0.7624262932$, the program bounds $D$ and $\mathbb E w_0$ from
below and $\mathcal V_L$ from above. It combines them to bound
$\mathcal S_a(m)$ from above by a number below $-5.55\times10^{-11}$.
The next line reports the same test after rescaling the last slope to one.
Both upper bounds must be negative.

## Optional figure reproduction

Running the proof checks requires no plotting packages. Figure 3 uses
[slack.csv](results/slack.csv), with one certified lower bound per finite
half-interval rounded down to 14 decimal places. To regenerate that table
in a separate file, run

```sh
python -B verify_lower.py --csv slack-recomputed.csv
```

To draw the figures, run the following commands from the same directory.
The plots are written next to the scripts in `figures/`.

```sh
python -m pip install numpy==2.1.3 matplotlib==3.9.3
python -B figures/plot_overview.py
python -B figures/plot_comparison.py
python -B figures/plot_slack.py
```

[SHA256SUMS.txt](SHA256SUMS.txt) lists SHA-256 digests for the distributed
files, with paths relative to this directory.

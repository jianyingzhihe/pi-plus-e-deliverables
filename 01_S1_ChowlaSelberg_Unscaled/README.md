# Irrationality measures for unscaled Chowla–Selberg gamma quotients

Wenkang Wei · [Manuscript](paper/main.pdf) · [LaTeX source](paper/main.tex)

This repository accompanies the paper on rational approximation to unscaled gamma quotients. The nine rows of Table 1 use a field norm, a common denominator for the Gauss approximants, and an identified period coefficient at each embedding selected for cancellation.

## Reproduce the computations

Use Python 3.13 with `python-flint==0.9.0`. From the repository root run:

```sh
python -m pip install python-flint==0.9.0
python certificates/order_bounds.py
python certificates/quadratic_periods.py
python certificates/conductor_periods.py
python certificates/check_gamma_values.py
python certificates/cs4_bound.py
```

The first program encloses a transfer constant for each listed order and set of embeddings. The larger list includes candidates and previously studied examples. An entry becomes a bound on a named gamma quotient once the period identities in the paper are established for that entry. The output's last column rounds upwards.

The next two programs certify the period coefficients by testing the differentiated modular equations and the Chowla–Selberg product in exact rational polynomial rings. Sign and root identification use enclosing real and complex intervals. The fourth program independently evaluates the defining gamma products and tests the period values at 30 embeddings to absolute tolerance $10^{-150}$. The last program gives a second enclosure for the order $-64$ transfer constant using only the Python standard library.

## Machine-checked identities

Install Lean 4.16.0 and run:

```sh
lake build
```

[CS4Measure](CS4Measure) proves the quadratic norm arithmetic at order $-64$, nonvanishing of the determinant of successive even convergents, and the four prime residue inequalities used in the denominator bound. [QuadraticPeriod51.lean](QuadraticPeriod51.lean) checks the level-three modular equation, its simple branches, and the cleared period ratio and product identities at order $-51$. [QuarticPeriod8.lean](QuarticPeriod8.lean) checks the cleared period identity at both selected embeddings of order $-288$, including both modular equations and their nonzero partial derivatives. The conditional theorem in [CertifiedConstants.lean](CS4Measure/CertifiedConstants.lean) derives a rational-approximation exclusion with exponent 11.9177 from explicit assumptions on a sequence and its growth in two embeddings. [Supplementary checks](VerifiedExtensions) give explicit biquadratic norm and modular identities at order $-288$ and a second-derivative identity at $-51$. The Lean build uses only the standard library. The proof of the irrationality exponents also uses the analytic and modular arguments in the manuscript and the separate exact computation certificates.

## Build the manuscript

Run `pdflatex main.tex` twice in the `paper` directory. All references and tables are included in the LaTeX sources.

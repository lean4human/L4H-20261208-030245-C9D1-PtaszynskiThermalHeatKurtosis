# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Ptaszyński’s conjecture on nonnegative heat-current kurtosis under temperature driving

## Original statement

    Ptaszyński’s conjecture in §III A, item 3, Eq. (19) of arXiv:2204.08421v4 states that the steady-state heat-current kurtosis in a finite classical Markov network driven solely by temperature differences is nonnegative. For any counted bath, let $c_m=\chi^{(m)}(0)$ be the scaled cumulants of the heat delivered to that bath. Whenever $c_2>0$, must $\mathcal K^h=c_4/c_2\ge 0$ hold?

## Source or original work

    Krzysztof Ptaszyński, Bounds on skewness and kurtosis of steady state currents, arXiv:2204.08421v4 (2022). Journal DOI 10.1103/PhysRevE.106.024119. §III A, item 3, Eq. (19), p. 3. The author reports a numerical screen in §III D.

## Definitions and assumptions

    Use a finite nonempty state set, finitely many baths at positive inverse temperatures, fixed state energies, and nonnegative bath-resolved off-diagonal jump rates. Each present edge has a reverse edge in the same bath. For the jump $j\to i$, the ratio of the forward to the reverse rate is $\exp[-\beta_a(E_i-E_j)]$ in bath $a$. The heat entering bath $a$ at that jump is $E_j-E_i$, with temperature differences as the sole driving forces and no independent work or chemical bias. To count one bath’s heat, weight that bath’s rates by $\exp[-t(E_i-E_j)]$, keep all other contributions at zero counting field, and use the escape diagonal of the untilted column generator. Take the dominant real characteristic root $\chi$ with $\chi(0)=0$ and four continuous derivatives at zero as in the finite spectral formulation of §III D.

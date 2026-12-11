# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Sharpness of the fermionic high-degree energy and free-energy bounds

## Original statement

    For each fixed number $m\ge 1$ of fermionic modes per site, are the constants in the high-degree energy and free-energy estimates both uniformly sharp? Given any $c\in\mathbb R$ with $c<1$ and any degree cutoff $D_0\in\mathbb N$, determine whether there is a system as specified below with $D\ge D_0$ and a finite inverse temperature $\beta>0$ satisfying
    $$
    \Delta_E(H)=\sqrt{\frac{2m}{D}},
    \qquad
    \Delta_F(H,\beta)>c\sqrt{\frac{2m}{D}}.
    $$

## Source or original work

    Amir-Reza Negari, Farzin Salek, Zoltán Zimborás, Aram Harrow, Patrick Hayden, and Jens Eisert. Approximation theorems for fermionic Gaussian states. arXiv:2610.01860v1, 1 October 2026. Section VI (Conclusion), p. 26, on Theorem III.1, equation (44), p. 8, and Theorem III.5, equation (79), p. 12.

## Definitions and assumptions

    Let $G=(V,E)$ be a finite simple $D$-regular graph with $|V|\ge 1$ and $D\ge 1$. Put $m$ fermionic modes at each vertex and write $\gamma_i$ for its column of $2m$ Majorana operators. Choose an orientation of each edge. The interactions and their average obey
    $$
    H_{ij}=\mathrm i\,\gamma_i^{\mathsf T}K_{ij}\gamma_j,\qquad
    K_{ij}\in\mathbb R^{2m\times 2m},\qquad
    \lVert H_{ij}\rVert_{\mathrm{op}}\le 1,\qquad
    H=\frac{1}{|E|}\sum_{(i,j)\in E}H_{ij}.
    $$
    Let $\mathcal P$ be the physical density operators, which commute with total fermionic parity, and let $\mathcal P_{\mathrm{prod}}$ be products of density operators that each commute with the corresponding site's parity. The product-state infimum is unchanged if the factors are restricted to pure parity eigenstates, since each local parity-preserving density operator is a mixture of such states. The energy gap is
    $$
    \Delta_E(H)=\inf_{\phi\in\mathcal P_{\mathrm{prod}}}\operatorname{tr}(H\phi)
    -\inf_{\rho\in\mathcal P}\operatorname{tr}(H\rho).
    $$
    For $\beta>0$ define the Gibbs state $\rho_\beta$, the product $\sigma_\beta$ of its one-site marginals, and the free-energy functional by
    $$
    \rho_\beta=\frac{e^{-\beta H}}{\operatorname{tr}(e^{-\beta H})},\qquad
    \sigma_\beta=\bigotimes_{i\in V}\rho_\beta^{Q_i},\qquad
    F_\beta(\omega)=\operatorname{tr}(H\omega)-\frac{S(\omega)}{\beta},
    $$
    where $Q_i$ is the site at $i$ and $S(\omega)=-\operatorname{tr}(\omega\log\omega)$ is the von Neumann entropy. The inverse temperature is conjugate to the edge-averaged Hamiltonian. The free-energy gap is $\Delta_F(H,\beta)=F_\beta(\sigma_\beta)-F_\beta(\rho_\beta)$.

## Source attribution

Authors: Amir-Reza Negari, Farzin Salek, Zoltán Zimborás, Aram Harrow, Patrick Hayden, Jens Eisert

Location: Section VI (Conclusion), p. 26, on Theorem III.1, equation (44), p. 8, and Theorem III.5, equation (79), p. 12.

Negari, Salek, Zimborás, Harrow, Hayden, and Eisert posed the question and proved the two upper bounds. Trureturing issue #15127 records the quantified uniform formulation. The repository declaration GaussianHighDegreeSharpness.result proves that formulation.

Previous manuscript commit: `df30989c6eafadc26c553f5e87dc7341db5f33d4`

## 中文题面

固定每个格点的费米子模式数 $m\ge 1$。当图的度数可以任意大时，能量与自由能估计中的常数是否均为最优？给定任意满足 $c<1$ 的实数 $c$ 和任意度数下界 $D_0\in\mathbb N$，问是否存在如下所述的系统，其度数满足 $D\ge D_0$，并存在有限的逆温度 $\beta>0$，使得
$$
\Delta_E(H)=\sqrt{\frac{2m}{D}},
\qquad
\Delta_F(H,\beta)>c\sqrt{\frac{2m}{D}}.
$$

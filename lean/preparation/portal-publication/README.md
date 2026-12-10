# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Irreducibility of the power-of-two necklace polynomials (Amdeberhan–Can–Moll, Problem 3.3)

## Original statement

    Prove that the necklace polynomial $N_{2^j}(Y)$ is irreducible in $\mathbb{Q}[Y]$ for every integer $j\ge 0$.

## Source or original work

    Tewodros Amdeberhan, Mahir Bilen Can, and Victor H. Moll. Broken Bracelets, Molien Series, Paraffin Wax and an Elliptic Curve of Conductor 48. arXiv:1106.4693v1 (23 June 2011). §3, Problem 3.3, p. 11. Equation (3.2), p. 10, defines the polynomials.

## Definitions and assumptions

    For each integer $t\ge 1$, let $N_t(Y)\in\mathbb{Q}[Y]$ be the necklace polynomial given by equation (3.2).
    
    $$N_t(Y)=\frac{(1+Y)^t+(1+Y^2)^{\lfloor t/2\rfloor}(1+Y)^{t\bmod 2}}{2}.$$

## Source attribution

Authors: Tewodros Amdeberhan, Mahir Bilen Can, Victor H. Moll

Location: arXiv:1106.4693v1, §3, Problem 3.3, printed and PDF p. 11. Definition and closed form (3.1)–(3.2), printed and PDF p. 10.

Amdeberhan, Can and Moll posed the problem and established the odd-multiple divisibility in Corollary 3.2. Guersenzvaig’s earlier polynomial composition criterion applies after a change of variables. The TrureTuring dossier records this application, a written field-norm proof and a complete rational irreducibility theorem checked in a scratch Lean development.

Previous manuscript commit: `38b91351dea62cbf847eab28994e9759f2c770b8`

## 中文题面

证明对每个整数 $j\ge 0$，项链多项式 $N_{2^j}(Y)$ 在 $\mathbb{Q}[Y]$ 中不可约。

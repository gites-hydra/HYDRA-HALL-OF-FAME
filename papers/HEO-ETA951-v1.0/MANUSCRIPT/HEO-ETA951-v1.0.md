# Local attraction and explicit intra-cluster detuning bounds for a 2+1 relative periodic orbit in an adaptive three-oscillator network

**HYDRA Research Programme**

Human programme lead (responsible role). Prepared edition v1.0.

## Abstract

We study a three-node adaptive Kuramoto–Sakaguchi network with directed coupling weights, no self-coupling, phase lag \(\pi/3\), and fixed adaptation rate \(1/25\). At equal intrinsic frequencies the network admits a relative periodic orbit consisting of two in-phase oscillators and a third oscillator drifting relative to them. We give a source-bound computer-assisted local certificate for this orbit and for its persistence under a detuning of the second oscillator relative to the first, with the third intrinsic frequency kept equal to the first. The construction uses a symmetry-twisted half-return map on a seven-dimensional section, an exact rational quadratic metric, signed parameter sensitivities and a quadratic predictor. Conditional on the stated validated numerical enclosure premises, at zero detuning the half-return map contracts an invariant ball of radius \(0.0001960784\) about the true fixed point with constant less than \(0.95092\). Uniformly for \(|h|\le 1/20000\), the map has a unique fixed point in a specified predictor ball and contracts a true-centred ball of radius \(0.0000205155\) with constant less than \(0.944516\). The full physical return is the square of the twisted map. A supplementary certificate covers \(|h|\le107/2000000\) at a smaller positive radius. Exact rational checks, same-backend reproduction, and recorded Taylor coefficients with separately checked interval assembly support the result. The bounds are sufficient local certificates, not estimates of the actual stability boundary. No independent validation of the interval backend or claim of scientific priority is made.

**Keywords:** adaptive phase oscillators; partial frequency synchronization; relative periodic orbit; computer-assisted proof; interval arithmetic; Poincaré map; contraction.

## 1. Introduction

Adaptive phase oscillator networks combine the dynamics of phases with the evolution of coupling weights. Even small systems can exhibit frequency clusters, because the weights evolve with the phase differences rather than being fixed at a common value. Here the object of interest is the local stability and quantitative persistence of a particular two-plus-one orbit, not a classification of all cluster states.

Multicluster solutions in adaptive Kuramoto–Sakaguchi networks are studied in [1]. Related work considers solitary states [2], conditions for cluster existence and stability in other adaptive models [3,4], and partial synchronization in small adaptive networks [5]. These results motivate the choice of a small system but do not by themselves imply the numerical bounds given here. Qualitative persistence of a hyperbolic attracting periodic orbit under smooth perturbation is standard. Our aim is the more specific, quantitative problem of giving a common explicit detuning interval and an attraction neighbourhood in all transverse section coordinates at a fixed, non-asymptotic adaptation rate.

The method combines established techniques: a scalar shooting equation, validated integration of a state and its variational system, a fixed quadratic norm, transport bounds, and a contraction mapping argument. It is not presented as a new general computer-assisted proof method. In particular, the distinction between the neighbourhood in which a fixed point is located using a predictor and a neighbourhood centred at that actual fixed point is essential to the result.

The numerical evidence used in this article is frozen. The proofs below separate algebraic implications of explicit enclosure premises from the generation and verification of those premises. This distinction matters because a successful exact check of rational inequalities does not establish that the input intervals enclose the required derivatives. Section 8 describes the extent of numerical reproduction and separate arithmetic checks. The present draft does not claim independent backend validation.

## 2. Model and return map

### 2.1. Physical equations and relative coordinates

Let \(\theta_i\in\mathbb R/(2\pi\mathbb Z)\) for \(i=1,2,3\) and let \(K_{ij}\in\mathbb R\) for \(i\ne j\). We consider

\[
 \dot\theta_i=\omega_i+\frac13\sum_{j\ne i}K_{ij}\sin(\theta_j-\theta_i-\delta),
 \qquad
 \dot K_{ij}=\varepsilon\bigl(\cos(\theta_j-\theta_i)-K_{ij}\bigr),
 \tag{1}
\]
where \(\delta=\pi/3\), \(\varepsilon=1/25\), \(\omega_3=\omega_1\) and \(h=\omega_2-\omega_1\). There are six directed weights. Self-coupling is absent. Only the detuning \(h\) is varied.

Common phase shifts leave the relative dynamics unchanged. Write \(x=\theta_2-\theta_1\), \(y=\theta_3-\theta_1\), and use the section coordinates

\[
 z=(x,K_{12},K_{13},K_{21},K_{23},K_{31},K_{32}).
\]

In the reduced eight-dimensional system define

\[
\begin{aligned}
 V_1&=(K_{12}\sin(x-\delta)+K_{13}\sin(y-\delta))/3,\\
 V_2&=(K_{21}\sin(-x-\delta)+K_{23}\sin(y-x-\delta))/3,\\
 V_3&=(K_{31}\sin(-y-\delta)+K_{32}\sin(x-y-\delta))/3 .
\end{aligned}
\tag{2}
\]
Then \(\dot x=V_2-V_1+h\) and \(\dot y=F_y=V_3-V_1\). On the tubes used below \(F_y>0\). Thus a lift of \(y\) can be used as the independent variable. Dividing the seven physical state derivatives by \(F_y\) gives the phase equation
\[
 z'=g_h(y,z)=g_0(y,z)+h b_f(y,z),\qquad b_f=e_x/F_y,
 \tag{3}
\]
where \(e_x=(1,0,\ldots,0)^\top\). A prime in (3) denotes differentiation with respect to \(y\). All derivatives with respect to \(h\) below are at fixed phase, not fixed physical time.

The clock bound \(1/10<F_y<3\) on the enclosing tube implies that the physical time required to advance by \(\pi\) lies between \(\pi/3\) and \(10\pi\). The derivative of the phase endpoint map at fixed \(y=\pi\) is the derivative of the physical section map, since the state-dependent physical hitting time is already accounted for by the change of independent variable. No additional event-time derivative is appended to the variational endpoint.

### 2.2. Twist and full return

Set
\[
 T=\operatorname{diag}(1,1,-1,1,-1,-1,-1).
\]
Here \(T\) denotes the sign involution (called \(K\) in the source certificate), not a coupling matrix. Direct substitution in (2)–(3) gives \(T^2=I\),
\[
 F_y(y+\pi,Tz)=F_y(y,z),\qquad
 g_h(y+\pi,Tz)=Tg_h(y,z).
 \tag{4}
\]
The term \(h e_x/F_y\) obeys the same equivariance. Let \(\Phi_h(z)\) be the phase flow from \(0\) to \(\pi\), wherever the positive-clock tube proves it exists. Define the twisted half-return \(S_h=T\Phi_h\), acting in the coordinates of the section \(y=0\). This is a symmetry identification, not an ordinary physical return at \(\pi\).

If \(S_h\) maps a section ball \(B\) into itself, then \(\Phi_h(B)\subset TB\). Equation (4) makes the second half of the physical flow well-defined there, with map \(T\Phi_h T\). Hence the full return on \(y=0\bmod 2\pi\) is
\[
 P_h=(T\Phi_h T)\Phi_h=S_h^2 \quad\text{on }B.
 \tag{5}
\]
This construction does not require the twist to preserve the quadratic metric. The sign is applied once at each half-return endpoint. A Lipschitz bound \(c<1\) for \(S_h\) on an invariant ball gives a bound \(c^2\) for \(P_h\) on the same ball. Their fixed point is the same there.

### 2.3. Central orbit

At \(h=0\), the manifold \(x=0\), \(K_{12}=K_{21}=1\), \(K_{13}=K_{23}=K_{31}=K_{32}=q\) is invariant by (1). On it,
\[
 D(y,q)=\frac{\sqrt3}{2}-q\left(\frac32\sin y+\frac{\sqrt3}{2}\cos y\right),
 \quad F_y=D/3,\quad
 q'=\frac{3\varepsilon(\cos y-q)}{D}.
 \tag{6}
\]
For initial value \(a\), denote the scalar solution by \(q(y;a)\) and let \(F(a)=q(\pi;a)+a\). The numerical premise E1 in Section 3 gives existence of these scalar solutions for all
\[
 I_*=\left[49033427341/3355443200000,\ 
                 24516713671/1677721600000\right],
 \tag{7}
\]
positive denominator throughout, and opposite endpoint signs \(F(\inf I_*)<0<F(\sup I_*)\). The scalar variational equation implies
\[
 F'(a)=1+\exp\left(\int_0^\pi \partial_q f(y,q(y;a))\,dy\right)>1,
 \qquad f=3\varepsilon(\cos y-q)/D .
\]
Thus exactly one root \(q_*\) belongs to this bracket. By symmetry, \(z_*=(0,1,q_*,1,q_*,q_*,q_*)\) satisfies \(S_0(z_*)=z_*\) exactly. The second half of the orbit follows from (4). The common phase need not return; the orbit is periodic in the reduced system and relative periodic in the full one.

The midpoint of \(I_*\) is not substituted for \(q_*\). A recorded strictly negative midpoint evaluation supplies a negative control; it is not used as an existence premise. The augmented interval integration covers the entire bracket in its initial weight coordinates.

For the central orbit, \(x=0\) and the lift of \(y\) advances by \(2\pi\) per full return. The positive-clock local trajectories in the certificates remain in the specified tube near \(x=0\). Thus the continued fixed-point orbit also has zero winding of the lifted \(x\) and one positive winding of \(y\) per full return. The first two oscillators have equal mean frequencies, while the third has a greater mean frequency. At nonzero \(h\), the claim is frequency synchronization of the pair, not exact equality of its instantaneous phases.

## 3. Numerical enclosure premises and metric

We use the following premises, denoted collectively by E. They describe the mathematical content of the supplied interval records. Their numerical generation is qualified by the correctness of the ball library, the Taylor/Jet implementation and the recorded execution. All statements in Sections 4–6 concerning certified bounds are conditional on E. The enclosure records and exact rational witness data are identified by stable asset identifiers in the accompanying evidence ledger. The ledger, rather than a decimal summary or a software status, specifies the exact premises.

**E1 (root).** The scalar solutions of (6) for the bracket (7) are enclosed on 1024 phase cells, with \(D>0\) and the two strict signs of Section 2.3. The root record contains three runs: the lower endpoint, the upper endpoint and the entire bracket. This gives 3072 step records. The interval signs in the original root record are approximately \(-2.6584363560\times10^{-13}\) and \(+2.5419144599\times10^{-13}\); the sign proof uses the exported rational interval endpoints, not these rounded values.

**E2 (tube and continuation).** On each of the 1024 cells, a convex product box contains the infinity-norm tube of radius \(1/100\) about the true reference state \(z_{\rm ref}(y)\) on the central orbit. It has \(x\in[-1/100,1/100]\), \(K_{12},K_{21}\in 1+[-1/100,1/100]\), and each cross-weight in the scalar cell enclosure enlarged by \(1/100\). On these boxes the original records bound
\[
 1/10<F_y<3,\qquad
 \|D_zg_0\|_\infty\le7,\qquad
 \|D_z^2g_0\|_{\infty,\mathrm{bil}}\le72,\qquad
 \|D_z F_y\|_1<3.
 \tag{8}
\]
The Hessian estimate is the maximum ordered sum over both input indices in an output component, which bounds the induced bilinear norm. The derivative of the detuning term follows from (3).

**E3 (central derivative).** The augmented integration of \(z'=g_0\) and \(J'=D_z g_0\,J,\ J(0)=I\), encloses the 7 state and 49 matrix entries through \(\pi\) for initial states including \(z_*\). There are 128 phase segments. The signed derivative of the central map is \(A=TJ(\pi)\), enclosed by the signed endpoint matrix in the central record. The original rational metric record and the sharper integral-constant reconstruction give \(\|A\|_G\le\gamma<1\), with exact \(\gamma\) in asset E3c.

**E4 (domain transport).** For each listed domain \(D_i=(R_i,H_i)\), the phase flow exists to \(\pi\) for every \(z\in B_G(z_*,R_i)\) and \(|h|\le H_i\). It stays in the positive-clock tube, including the continuous phase trajectory, not just its section endpoint. The records bound
\[
 \sup_{z,h}\|D_z^2S_h(z)\|_{G,\mathrm{bil}}\le W_i,\qquad
 \sup_{|h|\le H_i}\|\partial_h D_zS_h(z_*)\|_G\le L_i .
 \tag{9}
\]
The symbol \(L_i\) here is the mixed derivative bound \(K_m\) of the source, not the infinity-norm field bound 7 in (8). All domains in this article use the original fixed \(G\). For the selected witnesses:

| Domain | \(R_i\) | \(H_i\) | \(W_i\) | \(L_i\) |
|---|---:|---:|---:|---:|
| t8 | \(1/5100\) | \(107/2000000\) | 332 | see exact record (unused at \(h=0\)) |
| t4 | \(1/5200\) | \(1/20000\) | 284 | \(408/5\) |
| t7 | \(1/5200\) | \(107/2000000\) | 321 | \(4693/50\) |

**E5 (predictor residual).** The rational vectors \(v,u\) below and their norm bounds \(n_v,n_u\) are the frozen predictor, not independently established exact derivatives of the fixed-point branch. Let \(m(h)=z_*+hv+h^2u/2\) and \(Q(h)=S_h(m(h))-m(h)\). The numerical records enclose the phase trajectories required to evaluate \(Q\), with both signs of \(h\), and establish
\[
 \|Q'(0)\|_G\le \mathcal{E}_1,\qquad
 \sup_{|h|\le H}\|Q''(h)\|_G\le M_2(H).
 \tag{10}
\]
Here \(\mathcal{E}_1=1237107000803441/4611686018427387904\). For \(H=1/20000\) use \(M_2=19960947610521468757/72057594037927936\), and for \(H=107/2000000\) use \(M_2=22812029592433732591/72057594037927936\). These are upper bounds from the original signed uniform remainder records; no third-derivative estimate is asserted. The symbol \(\mathcal{E}_1\) denotes the residual bound recorded under the source field `E1`, not the root premise E1.

**Metric.** For \(z\in\mathbb R^7\) write \(\|z\|_G=(z^\top Gz)^{1/2}\) and use the associated induced matrix and bilinear norms. All section balls are closed. The exact symmetric matrix is given in Appendix A. Rational LDL elimination verifies \(G-I\succ0\) and \(7\|G\|_\infty<64\). Consequently \(\|z\|_\infty\le\|z\|_G\le8\|z\|_\infty\), and conversion of the induced infinity norm to the induced \(G\)-norm costs at most 8. The sharper conversion bound used in the original reconstruction is \(C=5042291/1000000\), obtained from a convex quadratic maximum on the 128 vertices of the infinity unit cube. The source also uses this bound for \(TX\), since the twist preserves the infinity cube. This is not a claim that \(T\) is \(G\)-orthogonal.

For an interval enclosure of \(A\), let \(A_m\) denote its midpoint and let \(\sigma\) be the maximum row sum of entry radii. A rational Loewner test of \(\lambda^2G-A_m^\top G A_m\succ0\) bounds the midpoint norm. Adding \(C\sigma\) bounds the interval perturbation, yielding the sharper central constant \(\gamma\) in Appendix A. The earlier central record supplies a coarser bound \(19/20\); it is not substituted for \(\gamma\) in the quantitative witnesses.

## 4. Two quantitative local results

**Theorem A (equal frequencies, conditional on E1–E4).** For the system (1) at \(h=0\), the section point \(z_*\) in Section 2.3 is a fixed point of \(S_0\). The closed \(G\)-ball of exact radius
\[
 \rho_0=9999999949/51000000000000
\]
about \(z_*\) is invariant, and the half-return is Lipschitz there with constant at most the exact bound \(c_0=\gamma+332\rho_0<0.95092\). In particular the ball of rational radius \(0.0001960784\) is invariant. The full physical return is a contraction on these balls with constant at most \(c_0^2<0.90425\). This yields local attraction of the 2+1 relative periodic orbit modulo common phase, with the stated geometric contraction per full return, in all seven section coordinates.

*Proof.* Section 2.3 proves the fixed-point identity using E1 and the twist. E4 for t8 ensures the phase map is defined on a convex ball of radius \(1/5100\). The source radius \(\rho_0\) is strictly within this domain. From E3 and (9),
\[
 \|D_z S_0(z)\|_G\le \gamma+332\|z-z_*\|_G\le c_0
\]
on the ball. Integrating the derivative along the line segment to \(z_*\) proves invariance and contraction. Equation (5) transfers the bound to the full return. The scalar fixed point and positive clock give the orbit; smooth finite-time transport in the enclosing tube transfers section attraction locally to the relative orbit. This is not a contraction estimate at every physical time. The exact witness record also lists a domain v5 for its existence ball; the root identity already gives central existence, so this record linkage need not be confused with a logically necessary additional fixed-point premise. \(\square\)

**Theorem B (intra-cluster detuning, conditional on E).** For every real \(h\in[-1/20000,1/20000]\), \(S_h\) has exactly one fixed point \(z_h^*\) in the specified predictor ball
\[
 B_G(m(h),r),\qquad
 r=5061283366464939554858157/191846138366579336806400000000 .
\]
Here \(m(h)\) is defined in E5 and Appendix A gives the exact vectors. The predictor ball is invariant. The same fixed point has an invariant true-centred ball of exact positive radius \(\rho_B\) in witness B of the accompanying ledger, with \(\rho_B>0.0000205155\). On this true-centred ball the half-return Lipschitz bound is \(c_{\rm attr}<0.944516\); the full return has bound \(c_{\rm attr}^2<0.89211\). In particular these bounds hold on the closed ball of radius \(0.0000205155\). At \(h=0\), \(z_h^*=z_*\). The fixed points describe the continuing branch of locally attracting 2+1 relative periodic orbits in the certified domains. Uniqueness is local; it does not exclude other orbits elsewhere.

*Proof.* We give the common fixed-point argument explicitly, because the roles of the predictor and true-centred balls differ. From (10) and \(Q(0)=0\), Taylor's integral identity gives
\[
 Q(h)=h Q'(0)+h^2\int_0^1(1-s)Q''(sh)\,ds,
 \quad
 \|Q(h)\|_G\le a:=\mathcal{E}_1 H+\tfrac12 M_2(H)H^2
 \tag{11}
\]
for both signs. The displacement of the predictor is at most \(d_m=n_v H+n_uH^2/2\). Choose domain t4 and the exact witness radius \(r\). The scalar gates are
\[
 H\le H_i,\quad d_m+r\le R_i,\quad
 c=\gamma+L_i H+W_i(d_m+r)<951/1000,\quad a+cr<r .
 \tag{12}
\]
The derivative bound follows by first varying \(h\) at \(z_*\) and then varying \(z\) within the convex domain, using (9). For \(z\) in the predictor ball,
\[
 \|S_h(z)-m(h)\|_G
 \le \|S_h(z)-S_h(m(h))\|_G+\|Q(h)\|_G
 \le cr+a<r .
\]
Banach's theorem proves existence and uniqueness in this ball. The exact witness includes a smaller invariant predictor ball of radius \(r_{\rm in}>0\), with derivative bound \(c_{\rm in}=\gamma+L_iH+W_i(d_m+r_{\rm in})\) and \(a+c_{\rm in}r_{\rm in}<r_{\rm in}\). Thus the fixed point has error at most
\[
 e=\min\{r_{\rm in},a/(1-c_{\rm in})\},\qquad
 \|z_h^*-z_*\|_G\le d_m+e=:d_* .
 \tag{13}
\]
The bound on \(e\) follows from the fixed-point identity, (11), and contraction on the inner ball. The inner and outer fixed points coincide by uniqueness on the outer ball.

For an attraction domain \(D_j\), the true-centred witness satisfies
\[
 H\le H_j,\quad d_*+\rho\le R_j,\quad
 c_{\rm attr}=\gamma+L_jH+W_j(d_*+\rho)<951/1000,\quad \rho>0 .
 \tag{14}
\]
Consequently the true-centred ball lies in \(B_G(z_*,R_j)\), the derivative is bounded there by \(c_{\rm attr}\), and integrating along the segment from its centre shows invariance. The same reasoning applies to a smaller ball centred at the actual fixed point. The proof does not identify this ball with the predictor ball. For B use t4 also as the attraction domain. The exact witness satisfies (12)–(14), with its recorded \(r_{\rm in}\), \(e\), \(d_*\), \(\rho_B\) and \(c_{\rm attr}\); their exact values are bound to the source record in the evidence ledger.

At \(h=0\) the predictor centre is \(z_*\); uniqueness gives \(z_0^*=z_*\). Smoothness of the map and \(c<1\) make \(I-D_z S_h\) invertible at the fixed point. The strict inner self-map margin and continuity of \(m(h)\) identify the local implicit-function branches with the fixed point in the prescribed ball. Where the source constructions overlap in parameter, their section points lie in nested comparison balls about \(z_*\); the larger comparison ball must itself carry a derivative bound below one before this argument can identify their fixed points. This is the branch identification used in the frozen certificate, not a global continuation assertion. Equation (5) and the clock give the full return and relative orbit with the winding specified in Section 2. \(\square\)

**Supplementary witness B′.** The same argument (11)–(14), using t7 for both domains and its own exact predictor radii and remainder bound, holds on \(|h|\le107/2000000\). It gives an invariant true-centred ball of radius at least \(0.000000351529\), and exact attraction bound \(950999999679/10^{12}<951/1000\). The full-return bound is its square, strictly less than \(0.904401\). This is an attained witness, not a claim at a non-attained supremum. The wider parameter interval is associated with a much smaller guaranteed neighbourhood. B′ is a supplementary statement of the certificate rather than a separate main novelty claim.

## 5. Construction of the numerical premises

This section specifies how E was obtained. It is a reviewable description of the existing algorithms, not a second implementation or a proof of the correctness of every numerical primitive. The interval method is conventional validated integration; [6,7] provide background on validated initial-value problems and derivative enclosures.

### 5.1. Picard enclosures and Taylor integration

For a smooth ODE \(a'=f(s,a)\), a closed convex bounded box \(B\) containing an initial box \(I\) is an a priori enclosure on a step of positive length \(\Delta\) if
\[
 I+[0,\Delta]\,f([s_0,s_0+\Delta],B)\subseteq B .
 \tag{15}
\]
The right-hand side here is an enclosure of the set of field evaluations. If \(f\) is continuous and locally Lipschitz in the state on an open neighbourhood of the compact phase-state box, Picard iterates started from each constant initial state remain in \(B\). Their successive differences are majorized by the convergent factorial series from a uniform Lipschitz bound, and the limit satisfies the integral equation. Uniqueness follows by the usual Grönwall estimate. This argument does not require the step length times the Lipschitz constant to be smaller than one. Uncertainty in the step endpoints is covered by the enclosing phase interval and the upper bound on the step length.

Given such a tube, Taylor integration through order 16 encloses the endpoint by
\[
 I_{\rm end}\supseteq
 \sum_{k=0}^{16} C_k\,\Delta^k + C_{17}^{\rm tube}\,\Delta^{17}.
 \tag{16}
\]
Here \(C_k\) encloses the \(k\)-th solution coefficient at the initial phase and state, and \(C_{17}^{\rm tube}\) encloses the derivative of order 17 divided by \(17!\) at any admissible phase and state in the tube. For a vector system the remainder statement is componentwise, with possibly different intermediate points. The Taylor coefficient recurrence comes from substitution in the differential equation. Equation (16) is valid if the recurrence and interval evaluation of its coefficients and remainder are sound. The positive clock keeps the denominator away from zero and makes the required local derivatives available. Dependencies between the input coefficients only reduce the true attainable set relative to this interval overapproximation.

The scalar shooting uses 1024 steps per run, order 16 and 256-bit ball arithmetic. For E3 the extended state \((z,J)\) has 56 components. It uses 128 segments, order 16 and 192-bit arithmetic, with the full root bracket in the four uncertain initial coordinates. Its interval box covers the true initial state, even though independently enclosing these four coordinates loses their correlation. The signed endpoint matrix is obtained by applying the twist to the rows of the unsigned variational endpoint. Positive-clock tests and tube-image inclusions are recorded on every step.

Arb [8] provides midpoint-radius ball arithmetic with rigorous error bounds, not simply two independently rounded floating endpoints. The implementation converts rational inputs to balls, rejects division by a ball containing zero, and exports outward rational bounds. Its comparisons must certify the stated inequality or containment; failure to certify a strict inequality does not establish its converse. The observed replay environment is Python 3.12.7, python-flint 0.9.0, with FLINT 3.6.0 observed in the later evidence recording. The versioned wrapper and library documentation were reviewed [9,10]. These observations and diagnostic containment tests do not amount to a formal verification of Arb or of the custom truncated-power-series and Jet routines.

### 5.2. Central transport and signed parameter sensitivity

Let \(J(y)\) be the central variational matrix, and \(U(t,s)=J(t)J(s)^{-1}\). At a node \(s\) choose a trial point inverse \(C_s\) and bound \(d=\|I-J(s)C_s\|_\infty<1\). Then
\[
 U(t,s)=(J(t)C_s)(J(s)C_s)^{-1}.
\]
The Neumann series bounds the row error relative to \(J(t)C_s\) by the absolute row sum times \(d/(1-d)\). This yields enclosures for transport between nodes; continuous phase-cell bounds also enclose points between nodes.

Write \(A_0(y)=D_zg_0(y,z_{\rm ref}(y))\), \(\beta(y)=1/F_y(y,z_{\rm ref}(y))\). The fixed-start parameter derivative \(p_0\) satisfies
\[
 p_0'=A_0p_0+e_x\beta,\qquad p_0(0)=0,\qquad
 b=\partial_hS_h(z_*)|_{h=0}=Tp_0(\pi).
 \tag{17}
\]
The signed construction does not replace \(b\) by a scalar norm bound. On a phase cell of width \(\Delta\), the method bounds the central matrix and its phase derivatives through second order. For an interval of length \(\tau\le\Delta\), the first two Peano–Baker integrals are enclosed and the tail from order three is bounded in the infinity norm by \((L\tau)^3\exp(L\Delta)/6\), where \(L\) bounds \(\|A_0\|_\infty\) on the cell. The full-cell first integral is evaluated by the midpoint rule with a signed second derivative remainder enclosed by \(\Delta^3 A_0''/24\) in the componentwise sense. The second iterated integral lies in \(\tau^2/2\) times the product of two whole-cell matrix enclosures. Midpoint values of the scalar reference are enclosed from both ends of a cell and intersected with the source tube.

For the forced increment to a cell endpoint \(t\), the integrand \(f(s)=U(t,s)e_x\beta(s)\) has
\[
 f''(s)=U(t,s)\big[(A_0^2-A_0')e_x\beta-2A_0e_x\beta'+e_x\beta''\big].
 \tag{18}
\]
This follows from \(\partial_sU=-UA_0\). Integrating with the midpoint rule and the whole-cell enclosure of (18) retains signs. Local increments are transported and summed; central \(J\) enclosures are intersected with the validated central tubes. The twist is applied once to the endpoint of (17).

The signed enclosure from this construction is intersected with the previously obtained signed sensitivity boxes (v9 and x4). Their validity is a logical dependency, not merely a software dependency: the intersection encloses the true value only if both operands do. The older quadrature uses central transport, cellwise field enclosures and a forcing propagation bound with its own first-order transport remainder. The evidence ledger identifies these older inputs and their generator. A subsequent arithmetic check confirms that the two historical signed boxes agree and that the recorded intersections have exactly the stated rational endpoints. This does not independently generate either operand.

### 5.3. Bounds on perturbed trajectories and derivatives

Uniform map derivatives require uniform existence along the entire phase trajectory for the section and parameter boxes. Let \(r_t\) denote an infinity-norm trajectory tube radius, distinct from the predictor radius \(r\). With the transport majorants of the original reconstruction, an estimate of the form
\[
 \|z_h(y;z)-z_{\rm ref}(y)\|_\infty
 \le x_0+H_c r_t^2/2+D_c H_i r_t < r_t
 \tag{19}
\]
holds before any first exit from the tube, where \(x_0\) bounds the linear initial displacement and signed forcing, and \(H_c,D_c\) are the integral majorants of the source. If \(r_t<1/100\), continuity excludes the first exit, and smoothness and the positive-clock compact enclosure give continuation to \(\pi\). The proof uses the strict inequality before the first exit; a small endpoint deviation alone would not justify continuation.

The recorded first-exit and transport inequalities use bounds on \(U\), \(D_z^2g_0\) and \(D_z b_f\). Perturbation identities for the forward and backward variational systems give inequalities of the form \(a_0\le M+w a_0\), where the corresponding accumulated weights satisfy \(w<1\); hence \(a_0\le M/(1-w)\). These inequalities bound the changed transport and derivative components throughout the phase range.

For the tighter domains the metric factorization \(G=L^\top D_G L\) is used, with \(D_G\) positive diagonal. (Here \(L\) is a factor of the metric, not the bound \(L_i\) in (9).) For a row of \(J L^{-1}\), Cauchy–Schwarz in the \(D_G\)-weighted norm bounds the infinity displacement of a \(G\)-ball. The initial-displacement term in (19) uses that row dual-norm bound rather than a generic infinity-box bound. The spatial second variation is transported with forcing \(D_z^2g_h[J_h L^{-1},J_h L^{-1}]\); the mixed derivative at \(z_*\) has forcing \((D_z^2g_h[p_h,\cdot]+D_z b_f)J_h L^{-1}\). The endpoint transform uses rows of \(LTU\), with the corresponding backward transport error. Enclosing and summing these signed terms over the phase cells gives tensor and matrix boxes. Weighted sums of squared entry bounds in the factorized coordinates, with weights \(D_o/(D_iD_j)\) for the spatial Hessian and \(D_o/D_j\) for the mixed matrix, bound the two induced norms in (9) by Cauchy–Schwarz. Exact scalar checks verify the chosen rational upper bounds against the squared sums. This step uses the full enclosing boxes, not only sampled parameter values.

### 5.4. Quadratic predictor and residual

Differentiate the fixed-point equation at \((h,z)=(0,z_*)\). With \(A=D_zS_0(z_*)\) and the signed \(b\) of (17), the derivatives \(v_*,u_*\) of the local branch satisfy
\[
 (I-A)v_*=b,\qquad
 (I-A)u_*=\partial_{hh}S+2D_z\partial_hS\,v_*+D_z^2S[v_*,v_*].
 \tag{20}
\]
The inverse exists by the bound on \(A\). The stored rational \(v,u\) are approximations obtained from midpoint systems, not identified with \(v_*,u_*\). The bound on \(\|b-(I-A)v\|_G\) supplies \(\mathcal{E}_1\). The corresponding second-order residual is evaluated with \(v\), not with an unproved equality \(v=v_*\). In the central second variation the fixed-start, mixed and spatial forcing terms can be transported separately and also by their combined direction; the resulting valid enclosures are intersected. The exact checks take maxima of the convex quadratic form over the vertices of the input boxes.

For the finite parameter interval, we need a uniform residual along the actual predictor, not merely a second derivative at the central point. Let \(Z_h(y)\) start at \(m(h)\), \(w_h=\partial_h Z_h\) and \(t_h=\partial_h^2 Z_h\). With \(A_h=D_zg_h(y,Z_h(y))\),
\[
 \begin{aligned}
 w_h'&=A_h w_h+b_f,& w_h(0)&=v+hu,\\
 t_h'&=A_h t_h+D_z^2g_h[w_h,w_h]+2D_z b_f\,w_h,
        &t_h(0)&=u,\\
 Q''(h)&=Tt_h(\pi)-u.
 \end{aligned}
 \tag{21}
\]
The explicit second partial derivative of \(g_h\) in \(h\) at fixed state is zero, but the mixed term in (21) is not. It carries a factor of two. This formula is the twice differentiated composed flow, rather than an assumption of third-order cancellation in the predictor residual.

To establish a uniform bound, the original computation uses the first-exit estimate (19) along the predictor, with linear term bounded by \(H\sup\|p_0+Jv\|_\infty+H^2M\|u\|_\infty/2\). It bounds the difference of \(w_h\) from \(p_0+Jv\) using forward perturbation weights, the variation of the backward transport to \(\pi\), and the change in the initial response \(J_h(\pi)u\). After adding the \((A-I)u\) contribution, a signed box encloses \(Q''(h)\). Its \(G\)-norm bound is the stored \(M_2(H)\). The exact integral identity (11) then applies for every sign and magnitude in the closed interval. No extrapolation from \(h=0\), nor a bound for a higher-order predictor, is needed.

## 6. Exact witnesses and interpretation of the ranges

The evidence ledger supplies the complete rational witness tuples, including \(\gamma,v,u,n_v,n_u,\mathcal{E}_1,M_2\), domain data, predictor radius, inner radius, residual, centre error, true-centred radius and both contraction bounds. In particular it binds the record fields to the original certificate and distinguishes the numerical premises from the rational implications (11)–(14). These rational gates were checked in the earlier preparation and reproduction rounds. The v0.1 editorial round checked transcription and conservative display bounds without recomputing any numerical enclosure.

| Witness | Parameter bound \(H\) | Guaranteed displayed true-centred radius | Half-return upper bound (strict) | Full-return upper bound (strict) |
|---|---:|---:|---:|---:|
| A | 0 | 0.0001960784 | 0.95092 | 0.90425 |
| B | \(1/20000\) | 0.0000205155 | 0.944516 | 0.89211 |
| B′ | \(107/2000000\) | 0.000000351529 | 0.951 | 0.904401 |

All displayed radii are rational numbers rounded down from, or equal to, the corresponding attained certificate radius. All displayed strict upper bounds exceed the corresponding exact bound (including the squared bounds for the full return). Exact fractions are retained in the ledger. The radius in A is close to the domain radius \(1/5100\). In B the parameter interval reaches the t4 cap; the attraction radius is limited by the t4 domain radius, with a margin of \(10^{-12}\), while the contraction threshold \(0.951\) has appreciable positive slack. B′ reaches the t7 parameter cap and its true-centred radius at that parameter is constrained by the contraction threshold, with exact slack \(321/10^{12}\). These are different binding constraints. None identifies a physical bifurcation or a loss of actual stability.

The certificate therefore supplies explicit sufficient guarantees in a particular norm and section. No assertion is made that these radii or parameter bounds are optimal. Other initial states may be attracted without satisfying the certified predicate. An inherited result at much smaller radii and detuning scales supplies an earlier local foundation; the quantitative witnesses above are the focus of the article. The older local theorem is not re-proved in this draft.

The frozen atlas of 282 records documents other admissible domain/threshold choices, including frontier records and attained radius pairs. It is supplementary quantitative context, not a premise of Theorems A and B. In particular it contains comparisons of affine and quadratic predictors under specific matched conditions, not a proof of uniform quadratic dominance or a ratio of actual basin volumes. We omit a headline improvement factor for that reason.

## 7. Relationship to previous work and limitations of positioning

The phase law in [1] can be written using \(-\sin(\theta_i-\theta_j+\alpha)=\sin(\theta_j-\theta_i-\alpha)\). Its weight law with \(\beta=-\pi/2\) reduces to the cosine relaxation in (1). With \(\alpha=\delta\), \(N=3\), and no self-coupling, the model at \(h=0\) is an instance of this adaptive class. When self-coupling is retained in the broader model, its invariant diagonal set with diagonal weights equal to 1 contributes the same common frequency shift to all phases. The relative equations on that set agree; the present certificate does not cover the additional diagonal-weight directions outside it. Detuning within the pair is an additional parameter here, not a result imported from [1].

The literature already includes multicluster and solitary states, existence results for invariant tori under other adaptive laws, and examples of partial synchronization in three-oscillator models [1–5]. The inspected preprint of [1] includes exact and asymptotic cluster constructions and treats cluster stability numerically. The inspected preprint of [2] analyses solitary states in a different network setting; stability in its reduced solitary-state system is not a sufficient full-system condition. The inspected preprints of [3,4] give existence and small-parameter stability results under different hypotheses, not the present fixed-\(\varepsilon\) certificate with intra-cluster detuning. The example in [5] uses heterogeneous parameters and numerical evidence. We do not assert that these studies exhaust the relevant literature.

The proposed contribution is the particular finite-rate instance and explicit full-section contraction and detuning bounds, using standard validated-numerics tools rather than a new method. A prior search examined 345 unique citation records, with 76 lacking abstracts, together with targeted topical queries. Forward citation collection covered one generation in one citation database; access to final journal versions was incomplete. No directly corresponding computer-assisted result was identified within that search, but scientific priority is unresolved. The physical significance of the numerical detuning interval relative to actual continuation or stability boundaries is also unresolved. The v0.2 revision only verifies metadata for existing references; it does not extend the earlier literature search or assess priority anew. No physical-scale calibration or numerical continuation was performed for this draft.

## 8. Reproducibility and evidential boundary

The numerical premises E are generated by the recorded interval implementation. Subsequent exact checks, reproduction and supplemental evidence address different questions.

First, the central derivative and metric tests use exact rational positivity tests and rational norm bounds after interval enclosure generation. The original qualified review checked model identities, twist, metric and scalar atlas checks, with numerical scalar-root corroboration only. Its subsequent reporting corrections distinguish that corroboration from validated root enclosure and narrow historical replay claims. The review was not an independent validated enclosure reconstruction. Model identity and effort in that historical review were not independently attested.

Second, an isolated reproduction on the same type of Arb backend executed 23 constituent subprocesses successfully. It regenerated the central root, tube, midpoint, variational system and backend controls, the two selected inherited signed-sensitivity inputs, and all 16 later R3B domains and their variation records. Ten other earlier domains were retained as verified inherited records. The frozen reconstruction produced a byte-identical certificate. When the input enclosures were regenerated, the mathematical fields agreed, excluding explicitly enumerated execution metadata and the consequent source digests, which were checked against the new files. The two selected signed inputs and actual central enclosures were recalculated, not simply read. The combined reproduction launcher was tested in input-verification mode; its constituent stages were run separately, not an additional end-to-end execution of the launcher. The historical finalizer and formal R7 comparison were not replayed. A later strictly negative midpoint replay does not settle the earlier record of which midpoint test the original review actually ran. The true-root argument never relies on the midpoint.

Third, targeted instrumented copies recorded the scalar and augmented Taylor coefficient balls without changing the original mathematical expressions. The scientific fields agreed with both the original and reproduction records, apart from elapsed time. Each recorded ball is represented by exact dyadic midpoint and radius. A rational checker decodes it as \([m-r,m+r]\), evaluates the interval polynomial by Horner's rule with the recorded positive step interval, adds the remainder interval, and checks inclusion in the recorded endpoint ball and exported bounds. It also checks the recorded Picard image inclusion, initial-state linkage, indexing, clock and endpoint sign where applicable.

| Recorded component | Assemblies | Coefficients \(c_0,\ldots,c_{16}\) | Remainder coefficients \(c_{17}\) |
|---|---:|---:|---:|
| Scalar root, three 1024-step runs | 3072 | 52224 | 3072 |
| Augmented state/variation, 128 × 56 | 7168 | 121856 | 7168 |
| Total | 10240 | 174080 | 10240 |

All 10240 recorded assemblies passed the exact rational inclusion checks. This allows a reader to inspect the endpoint assembly without using Arb for that assembly. **It does not independently derive the coefficients, their rigorous remainder bounds, or the Picard images.** The second-variation mixed coefficient was checked by formal rational polynomial algebra with source bindings, not by formal verification of the full differentiation library. The signed-input lineage and exact barrier/intersection arithmetic were also checked; validity of the underlying enclosures is still inherited.

A subsequent, separate mathematical reader review of v0.1 recorded an initial assessment of the manuscript before its source-evidence assessment and preserved that checkpoint. The reviewer found A, B and the supplementary witness B′ supported under their explicit premises, with no defect in the main implication chain identified within the review scope. The final exact checker passed 15 of 15 groups (62,370 assertions), including 118 sampled Taylor component assemblies, not a repetition of all 10,240. Two earlier checker versions failed and were retained with corrections to the checking procedure; a finalization error was recorded separately, with a successful subsequent integrity readback. The review was claim-visible and session-local; historical exposure and the exact model identity were not verified. It was an internal project review, not journal peer review, and did not generate new enclosures, coefficients, remainders or Picard images independently, or use a second validated backend.

The reproducibility claim is thus deliberately bounded: same-backend reproduction of the central and selected later computations, plus separately checkable rational arithmetic on recorded intervals. The historical wheel and complete package-environment provenance are not available; equality of all historical compiled binaries has not been attested. No independent interval backend or formal proof of the library, Taylor series implementation or Jet code has been supplied. Diagnostic tests alone cannot establish those facts. Theorems A and B therefore remain conditional on E as stated in Section 3.

**Data and code availability.** The accompanying evidence package contains the recorded Taylor data, selected stored enclosures and exact arithmetic checkers for A, B and the supplementary witness B′. The checks cover recorded arithmetic and witness gates under the stated premises. The evidence package includes instructions and a SHA-256 manifest. The full generation corpus and historical backend binaries remain internal.

## 9. Conclusion

For the specific adaptive three-oscillator system (1), the symmetry-twisted section map gives a quantitative route from a scalar central orbit to local attraction in all seven transverse coordinates. Under the stated numerical premises the same rational metric certifies both central attraction and a uniform two-sided interval of intra-cluster detuning, with explicit neighbourhoods around the actual fixed points. The full physical return follows from the exact twist symmetry and invariance. The supplementary wider interval illustrates the trade-off between sufficient parameter coverage and guaranteed radius, rather than an actual stability boundary.

The main outcome is a finite-parameter local certificate, together with a documented separation between numerical enclosures, rational fixed-point gates and arithmetic evidence that can be checked without regenerating the interval coefficients. Extending the parameter range, establishing independent backend validity, determining physical significance and completing priority and release checks are outside the present result.

## Appendix A. Exact metric and predictor

The matrix \(G\) is \(10^{-8}\) times the following integer matrix in the stated section-coordinate order:
\[
\begin{pmatrix}
103087446 & 3920463 & -7730947 & -3920463 & 4845358 & 17578295 & 21282096 \\
3920463 & 226460503 & -31694549 & -70433958 & 34037938 & -650871 & 8878674 \\
-7730947 & -31694549 & 193486730 & 31694549 & -42519733 & -45199153 & -45387496 \\
-3920463 & -70433958 & 31694549 & 226460503 & -34037938 & 650871 & -8878674 \\
4845358 & 34037938 & -42519733 & -34037938 & 193703533 & -27029655 & -26841312 \\
17578295 & -650871 & -45199153 & 650871 & -27029655 & 299397119 & 143370575 \\
21282096 & 8878674 & -45387496 & -8878674 & -26841312 & 143370575 & 299397119
\end{pmatrix}
\]

The exact central bound is
\[
 \gamma=\frac{23881649919637109329000842552798398150085017628243315523882815782619246707}{26959946667150639794667015087019630673637144422540572481103610249216000000}.
\]
It is approximately \(0.88581963\), with the rational value used in all gates.

The following table gives the rational trial vectors \(v,u\), indexed in the order of \(z\). They are not exact branch derivatives.

| Coordinate | v | u |
|---|---:|---:|
| x | 117156169146603717/36028797018963968 | 31044714454692967/18014398509481984 |
| K12 | 1/72057594037927936 | -647388895289023259/72057594037927936 |
| K13 | 4570077709841049/72057594037927936 | 19881303271611835/18014398509481984 |
| K21 | 1/72057594037927936 | -647388895289023259/72057594037927936 |
| K23 | -7624876886508421/18014398509481984 | -109735669321449507/72057594037927936 |
| K31 | 4570077709841049/72057594037927936 | 79525207295541551/72057594037927936 |
| K32 | -7624876886508421/18014398509481984 | -109735672930274853/72057594037927936 |

Use \(n_v=61208227564646550409/18446744073709551616\) and \(n_u=302034410612112650911/18446744073709551616\) as upper bounds for their \(G\)-norms. The exact witnesses, including the long rational values of \(\rho_B,\rho_{B'}\) and their corresponding contraction bounds, are in the machine-readable evidence ledger. These are not defined by the rounded display table. The original certificate's record indices for A, B and B′ are 0, 10 and 11 (zero-based).

## References (working bibliography)

[1] R. Berner, E. Schöll and S. Yanchuk, *Multiclusters in Networks of Adaptively Coupled Phase Oscillators*, SIAM Journal on Applied Dynamical Systems 18(4), 2227–2266 (2019). DOI: 10.1137/18M1210150. Preprint arXiv:1809.00573.

[2] R. Berner, A. Polanska, E. Schöll and S. Yanchuk, *Solitary states in adaptive nonlocal oscillator networks*, The European Physical Journal Special Topics 229(12–13), 2183–2203 (2020). DOI: 10.1140/epjst/e2020-900253-0. Preprint arXiv:1911.00320.

[3] P. Feketa, A. Schaum and T. Meurer, *Synchronization and Multicluster Capabilities of Oscillatory Networks With Adaptive Coupling*, IEEE Transactions on Automatic Control 66(7), 3084–3096 (2021). DOI: 10.1109/TAC.2020.3012528. Preprint arXiv:1912.03922.

[4] P. Feketa, A. Schaum and T. Meurer, *Stability of cluster formations in adaptive Kuramoto networks*, IFAC-PapersOnLine 54(9), 14–19 (2021). DOI: 10.1016/j.ifacol.2021.06.141. Preprint arXiv:2006.00890 (v2).

[5] M. Rolim Sales, S. Yanchuk and J. Kurths, *Recurrent chaotic clustering and slow chaos in adaptive networks*, Chaos 34(6), 063144 (2024). DOI: 10.1063/5.0205458. Preprint arXiv:2402.17646.

[6] N. S. Nedialkov, K. R. Jackson and G. F. Corliss, *Validated solutions of initial value problems for ordinary differential equations*, Applied Mathematics and Computation 105(1), 21–68 (1999). DOI: 10.1016/S0096-3003(98)10083-8.

[7] P. Zgliczyński, *C¹ Lohner Algorithm*, Foundations of Computational Mathematics 2(4), 429–465 (2002). DOI: 10.1007/s102080010025.

[8] F. Johansson, *Arb: Efficient Arbitrary-Precision Midpoint-Radius Interval Arithmetic*, IEEE Transactions on Computers 66(8), 1281–1292 (2017). DOI: 10.1109/TC.2017.2690633.

[9] python-flint, version tag 0.9.0, wrapper source src/flint/types/arb.pyx. Versioned source reference retained in the evidence ledger.

[10] FLINT, version tag v3.6.0, ball arithmetic documentation doc/source/arb.rst. Versioned source reference retained in the evidence ledger.

*Bibliographic status:* The existing reference set is retained. The v0.2 revision checks bibliographic identities and fills the flagged journal metadata fields. Preprint access, DOI and publication-version checks, partial/full-text coverage and remaining limitations are distinguished in the accompanying bibliographic verification record. No priority claim, complete literature coverage claim or final journal format is implied.

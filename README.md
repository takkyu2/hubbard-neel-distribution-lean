# Exact Néel and Pair Order-Parameter Distributions in the Strong-Coupling Half-Filled Square-Lattice Hubbard Model

This standalone Lean 4.36.0 formalization proves the exact zero-temperature
limiting probability distributions of the macroscopic order parameters, the
ground-state expectations of all fixed ordered noncommuting spin and pseudospin
products, and all fixed-site local spin and checkerboard-signed pair correlation
words for the half-filled two-dimensional square-lattice Fermi--Hubbard model
(both repulsive $+U$ and attractive $-U$, with $t > 0$ and $U > 0$) along every
joint strong-coupling thermodynamic limit $\ell \to \infty$, $t/U \to 0^+$ at
arbitrary relative rates.

[Independent specification](Challenge.lean) · [Proof entry point](Solution.lean) ·
[Core proof export](Hubbard/Final.lean) · [Verification record](docs/Verification.md) ·
[Metadata](formalization.yaml) · [Citation](CITATION.cff)

## Model and Statement

On a periodic even square torus $\Lambda_\ell = (\mathbb{Z}/\ell\mathbb{Z})^2$
of side length $\ell = m + 1 \ge 2$ and volume $V = \ell^2$
([`Site`](Challenge.lean#L119), [`V`](Challenge.lean#L136)) with checkerboard
sign $\varepsilon_i = (-1)^{i_1 + i_2}$ ([`checker`](Challenge.lean#L134)), fix
any injective mode numbering
$o : \Lambda_\ell \times \{\uparrow,\downarrow\} \hookrightarrow \mathbb{N}$
([`Order`](Challenge.lean#L123)) defining the
Jordan--Wigner creation and annihilation operators
([`fermion`](Challenge.lean#L139)). For uniform nearest-neighbor hopping
$t > 0$ and on-site interaction $\pm U$ ($U > 0$), the electronic Hamiltonian
([`H`](Challenge.lean#L155)) is

$$
H_\ell(t, \pm U) = -t \sum_{i \in \Lambda_\ell} \sum_{a \in \{1,2\}} \sum_{s \in \{\uparrow,\downarrow\}} \bigl(c_{i,s}^\dagger c_{i+e_a,s} + c_{i+e_a,s}^\dagger c_{i,s}\bigr) \pm U \sum_{i \in \Lambda_\ell} n_{i\uparrow} n_{i\downarrow},
$$

minimized over the full canonical half-filled subspace
$(N_\uparrow + N_\downarrow)\psi = V\psi$ without imposing spin-population
balance, singlet symmetry, or a preferred mode ordering
([`half`](Challenge.lean#L152), [`ground`](Challenge.lean#L159)). At minimal
side $\ell = 2$, summing each positive-direction link and its reverse counts
each undirected periodic bond twice; [`Hubbard/SmallTorus.lean`](Hubbard/SmallTorus.lean)
also proves the exact pair-condensate identity $p_2 = 2 q_2 / 3$ for the
single-counted four-bond $2 \times 2$ torus.

Let $v$ and $w$ be canonical half-filled ground states of $H_\ell(t, +U)$ and
$H_\ell(t, -U)$ ([`Box`](Challenge.lean#L185)). Along any unit axis
$a \in S^2$ ([`UnitAxis`](Challenge.lean#L36)), define the repulsive staggered
magnetization $M(a) = V^{-1}\sum_i \varepsilon_i (a \cdot S_i)$
([`magnetization`](Challenge.lean#L171)), the attractive on-site pair mean
$D = V^{-1}\sum_i c_{i\downarrow} c_{i\uparrow}$ ([`Delta`](Challenge.lean#L174),
[`D`](Challenge.lean#L176)), the staggered charge
$C = V^{-1}\sum_i \varepsilon_i (n_{i\uparrow} + n_{i\downarrow} - 1)$
([`charge`](Challenge.lean#L178)), and the attractive pseudospin
$\Pi(a) = a_1 \frac{D^\dagger + D}{2} + a_2 \frac{D^\dagger - D}{2i} + a_3 \frac{C}{2}$
([`pseudospin`](Challenge.lean#L180)). Set the squared staggered magnetization
$q_\ell = \langle v, ((M^x)^2 + (M^y)^2 + (M^z)^2) v\rangle$
([`Box.q`](Challenge.lean#L206)) and the untruncated $s$-wave pair density
$p_\ell = V^{-2}\sum_{x,y} \langle w, \Delta_x^\dagger \Delta_y w\rangle$
([`Box.p`](Challenge.lean#L210)).

## Main Target (`HalfFilled.neel_distribution`)

The single top-level target [`HalfFilled.neel_distribution`](Solution.lean#L8)
proves [`HalfFilled.Target`](Challenge.lean#L288) via
[`Hubbard.Interface.solution`](Hubbard/Final.lean#L117), establishing five
conjunctive conclusions using only the standard axioms `propext`,
`Classical.choice`, and `Quot.sound`:

1. **Certified Heisenberg order radius and unique isotropic minimizer**
   ([`R`](Challenge.lean#L79), [`SpinClaim`](Challenge.lean#L112)): On the
   infinite square lattice $\mathbb{Z}^2$, let $R = M/2$ be the physical
   staggered-magnetization radius defined variationally from the gauged
   spin-1/2 XXZ ground states at $(1/2, 1, 2)$ ([`M`](Challenge.lean#L75)).
   Then $R > 0$, $R^2 \ge 81/10000$, and $2R^2/3 \ge 54/10000$. Among all
   translation-invariant states ([`TI`](Challenge.lean#L61)) minimizing the
   spin-1/2 Heisenberg energy density ([`spinEnergy`](Challenge.lean#L81),
   [`minimum`](Challenge.lean#L85)), there is a **unique** $SU(2)$-isotropic
   minimizer $\omega_*$ ([`isotropic`](Challenge.lean#L96)). Its
   single-component two-point correlation function admits a finite Borel
   spectral measure on the Brillouin torus ([`spectrum`](Challenge.lean#L103))
   whose Bragg atom at $(\pi, \pi)$ is uniquely $R^2/3 \ge 27/10000$
   ([`weights`](Challenge.lean#L109)).
2. **Exact finite-volume identities and nonvacuity**
   ([`FiniteClaim`](Challenge.lean#L255)): For every even side $\ell \ge 2$,
   arbitrary mode ordering, and all $t, U > 0$, canonical half-filled ground
   states exist for both signs; $p_\ell = \frac{2}{3} q_\ell$; every finite
   ordered product satisfies
   $\langle w, \Pi(a_1)\cdots \Pi(a_m) w\rangle = \langle v, M(a_1)\cdots M(a_m) v\rangle$;
   and $M(a)$ in $v$ and $\Pi(a)$ in $w$ share a common spectral law, while
   $C$ in $w$ admits a spectral law. (Uniqueness of the singlet ground states up
   to phase for all even $\ell \ge 2$ and uniqueness of finite-support spectral
   laws are proved in [`Hubbard/Transport.lean`](Hubbard/Transport.lean),
   [`Hubbard/MatchedTransfer.lean`](Hubbard/MatchedTransfer.lean),
   [`Hubbard/CheckLattice.lean`](Hubbard/CheckLattice.lean), and
   [`Hubbard/Born.lean`](Hubbard/Born.lean).)
3. **Scalar limits along arbitrary joint sequences**
   ([`Joint`](Challenge.lean#L225), [`ScalarClaim`](Challenge.lean#L264)): Along
   every sequence with even $\ell_n \to \infty$ and $t_n/U_n \to 0^+$ at
   arbitrary relative rates,

   ```math
   \lim_{n\to\infty} q_{\ell_n} = R^2 \ge \frac{81}{10000}, \qquad \lim_{n\to\infty} p_{\ell_n} = \frac{2}{3} R^2 \ge \frac{54}{10000}.
   ```

4. **All moments, universal Binder ratio $9/5$, and weak uniform laws**
   ([`MomentClaim`](Challenge.lean#L268), [`LawClaim`](Challenge.lean#L279),
   [`IntervalLaw`](Challenge.lean#L241)): For every fixed unit axis $a \in S^2$
   and $k \in \mathbb{N}$, all odd moments vanish and even moments converge to
   $R^{2k}/(2k+1)$ for $M(a)$ and $\Pi(a)$ and to $(2R)^{2k}/(2k+1)$ for $C$.
   The fourth-to-squared-second moment ratio (Binder ratio) converges
   universally to $9/5$. Every sequence of spectral measures choosing either
   $M(a)$ in $v_n$ or $\Pi(a)$ in $w_n$ at each step converges weakly to
   $\mathrm{Uniform}[-R, R]$, and the spectral laws of $C$ in $w_n$ converge
   weakly to $\mathrm{Uniform}[-2R, 2R]$.
5. **Ordered noncommuting products to spherical surface integrals**
   ([`MixedClaim`](Challenge.lean#L284), [`surfaceMoment`](Challenge.lean#L251)):
   For every finite ordered list $a_1, \dots, a_m \in \mathbb{R}^3$,

   ```math
   \lim_{n\to\infty} \langle v_n, M(a_1)\cdots M(a_m) v_n\rangle = \lim_{n\to\infty} \langle w_n, \Pi(a_1)\cdots \Pi(a_m) w_n\rangle = \int_{S^2} \prod_{j=1}^m \bigl(R \langle a_j, d\rangle\bigr)\, \mathrm{d}\sigma_{S^2}(d),
   ```

   where $\sigma_{S^2}$ is normalized surface area on the unit sphere $S^2$.

## Additional Verified Theorems in the `Solution` Closure

The same verified `Solution` build closure also contains:

- **Fixed-site local spin and pair correlation words**
  ([`Hubbard/PhysicalWords.lean`](Hubbard/PhysicalWords.lean),
  `Hubbard.SpinWords.local_words`): For even $\ell_n \ge 4$ with
  $\ell_n \to \infty$ and $t_n/U_n \to 0^+$, every finite fixed-site local spin
  ladder word in $v_n$ (allowing repeated sites) and the corresponding
  checkerboard-signed pair word in $w_n$ converge to $\omega_*(w)$.
- **Internal complete problem and uniform / iterated limits**
  ([`Hubbard/Answer.lean`](Hubbard/Answer.lean), `Hubbard.Problem.complete`;
  [`Hubbard/BothOrders.lean`](Hubbard/BothOrders.lean),
  `Hubbard.Problem.orders`, `Hubbard.Problem.uniform_scalars`): Proves uniform
  joint convergence and equality of both iterated $\liminf$ and $\limsup$ orders
  for $q$ and $p$.
- **Strong-coupling-first ordinary inner limit**
  ([`Hubbard/CouplingFirst.lean`](Hubbard/CouplingFirst.lean),
  `Hubbard.Problem.coupling_first`): At every fixed even side $\ell \ge 4$, the
  ordinary inner limit $t/U \to 0^+$ exists for $q_\ell$, $p_\ell$, and all
  single-axis moments and converges to $R^2$, $2R^2/3$, and $u_k(R)$ as
  $\ell \to \infty$.

Existence of an ordinary thermodynamic limit $\lim_{\ell\to\infty} q_{\ell, t/U}$
at a fixed positive ratio $t/U > 0$ lies outside the scope of these theorems.

## Repository Layout and Building

The repository is completely self-contained (3,098 Lean 4.36.0 `.lean` files
comprising `Challenge.lean`, `Solution.lean`, `Spec.lean`, 922 `Hubbard/`
modules including 118 generated `Hubbard/Trial/` certificates, 35 `XY/`
modules, and 2,138 `XXZ/` modules) and requires no parent repository or Python
generator. See [`docs/Verification.md`](docs/Verification.md) for the full
standalone x86-64 Linux verification record (resumed `lake build Solution`
5,795.51 s with zero OOM, stock `leanchecker --fresh` replay of all 11,542
external modules plus per-module replay of all 3,097 local modules across
14,639 closure modules / 62,646 distinct edges and 54,569 local theorems with
zero custom axioms, and all 6 audited top-level declarations strictly on
`[propext, Classical.choice, Quot.sound]`), archived development-closure
`con-ron --verified` logs (14,649 modules / 75,457 edges), and source SHA-256
digests.

```sh
lake exe cache get
LEAN_NUM_THREADS=4 lake build Solution
printf '%s\n' \
  'import Solution' \
  '#print axioms HalfFilled.neel_distribution' \
  '#print axioms Hubbard.SpinWords.local_words' \
  | lake env lean --stdin
```

Keep `Challenge` and `Solution` in separate Lean environments because both
declare `HalfFilled.neel_distribution`. The single `sorry` in
[`Challenge.lean`](Challenge.lean#L298) is the intentional challenge
placeholder; `Solution.lean` does not import `Challenge.lean` and compiles with
zero `sorry`.

## Authorship, Credits, and License

- **Author and responsible maintainer**: Kou Misaki (`Sakana AI`).
- **License**: [Apache-2.0](LICENSE) (see [NOTICE](NOTICE) for third-party
  credits and [formalization.yaml](formalization.yaml) for full provenance and
  AI-assistance disclosure).
- **Review status**: Self-assessed with archived Lean 4.36.0 and `con-ron`
  verification; no independent human peer review or external registry acceptance
  is claimed.

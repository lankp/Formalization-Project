/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Defs
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Mates.Qcqs
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Supported.CompactGeneration
public import DerivedCategoriesInGeometry.AlgebraicSpace.DualityForSpaces.Spaces.DualityBaseChangePasting
public import TopicsForDerivedCategoriesInGeometry.Duality.Characterizations
public import TopicsForDerivedCategoriesInGeometry.Duality.Chi
public import TopicsForDerivedCategoriesInGeometry.Perfectness.Characterization
public import TopicsForDerivedCategoriesInGeometry.RelativelyPerfect.Bounded

/-!
# GL26 Lemma 2.24 (`lem:neeman189`), the map `σ(f,E,G)` for `f^!`, over algebraic spaces

Guisado Villalgordo–Lank (GL26), **Lemma 2.24** (`lem:neeman189`; [Nee23, Theorem 1.8.9]), second
half: for `f : Y ⟶ X` in `(Sp/S)_{Noeth,sep,fp}` and `E, G ∈ D_qc(X)` there is a bifunctorial
morphism `σ(f,E,G) : Lf^*E ⊗^L f^!G ⟶ f^!(E ⊗^L G)`, an isomorphism if `E` is perfect, and an
isomorphism if `f` is of finite tor-dimension.

## Main results

For a Nagata compactification `c : f = p ∘ j` (`j` an open immersion, `p` proper) and
`f^! = Lj^* ∘ p^×` (`Duality.upperShriek`, GL26 `sec:duality_functors`,
[Nee23, Construction 9.4]), `sigma c E G` is the composite (Neeman's construction of `σ` from `χ`)

`Lf^*E ⊗ Lj^*p^×G ≅ Lj^*Lp^*E ⊗ Lj^*p^×G ≅ Lj^*(Lp^*E ⊗ p^×G) ⟶ Lj^*p^×(E ⊗ G)`

of `L(p ∘ j)^* ≅ Lj^* ∘ Lp^*` (Stacks 0D6D, AxiomMath's
`quasicoherentDerivedModulePullbackCompIso`),
the inverse of `Lj^*(A ⊗ B) ≅ Lj^*A ⊗ Lj^*B` (Stacks 07A4, AxiomMath's
`smallEtaleDerivedPullbackTensorIso`) and `Lj^*χ(p,E,G)`
(`library/TopicsForDerivedCategoriesInGeometry/Duality/Chi.lean`).

* `sigmaNat c`, `sigma c E G`, `sigma_naturality`: `σ` and its bifunctoriality;
* `isIso_sigma_of_perf`: **`σ(f,E,G)` is an isomorphism if `E` is perfect** (`χ(p,E,G)` is, Stacks
  0E5Q);
* `isIso_chi_and_isIso_sigma_of_perf`: the two perfect clauses of Lemma 2.24 together, in GL26's
  setting.

## Implementation notes

### Formal statements

* `f^!` and `σ` are those of the chosen compactification `c`, as in GL26 (`f^!` is defined from a
  compactification), and the statements hold for every compactification.  `f^!` does not depend
  on `c` up to isomorphism (`library/TopicsForDerivedCategoriesInGeometry/Duality/Domination.lean`,
  `nonempty_upperShriek_iso`);
  Lemma 2.24 says nothing about `σ` and those isomorphisms, and nothing is claimed here.
* The clause "if `f` is of finite tor-dimension, `σ(f,E,G)` is an isomorphism" (for all `E`) is
  `isIso_sigma_of_hasFiniteTorDimension`
  (`library/TopicsForDerivedCategoriesInGeometry/Duality/TorLocus/SigmaFiniteTorDimension.lean`),
  through [Nee23, Proposition 13.11]
  and Theorem 6.10.

## References

* [Nee23] Proposition 13.11, Theorem 1.8.9, Construction 9.4.
* [GL26] Lemma 2.24.
* [Stacks Project](https://stacks.math.columbia.edu), Tags 07A4, 0D6D, 0E55.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace DCAG.Duality

open DCAG.AlgebraicSpace

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- `σ` is the composite of the bifunctorial maps
`Lf^*E ⊗ Lj^*p^×G ≅ Lj^*Lp^*E ⊗ Lj^*p^×G ≅ Lj^*(Lp^*E ⊗ p^×G) ⟶ Lj^*p^×(E ⊗ G)`, the last being
`Lj^*` of `χ(p,-,-)`. -/
theorem sigmaNat_eq {Y X : AlgebraicSpaces B S hS} {f : Y ⟶ X} (c : Compactification f)
    (hXqc : IsQuasiCompactSpace B S hS X.1) (hXqs : IsQuasiSeparatedSpace X) :
    sigmaNat c hXqc hXqs =
      (Functor.isoWhiskerRight (NatIso.prod (pullQcCompactificationIso c) (Iso.refl _)) _).hom ≫
        (Functor.isoWhiskerLeft ((pullQc c.p).prod (upperTimes c.p (c.isQcqsHom_p hXqc hXqs)))
          (pullTensorIso c.j)).inv ≫
        Functor.whiskerRight (chiNat c.p (c.isQcqsHom_p hXqc hXqs)) (pullQc c.j) :=
  rfl

/-- **`σ` is bifunctorial** (GL26 `lem:neeman189`): natural in `E` and `G` jointly. -/
theorem sigma_naturality {Y X : AlgebraicSpaces B S hS} {f : Y ⟶ X} (c : Compactification f)
    (hXqc : IsQuasiCompactSpace B S hS X.1) (hXqs : IsQuasiSeparatedSpace X)
    {E E' G G' : (AlgebraicSpace.Dqc X).FullSubcategory} (h : E ⟶ E') (g : G ⟶ G') :
    ((tensorQcBi B S hS Y).map ((pullQc f).map h)).app ((upperShriek c hXqc hXqs).obj G) ≫
        ((tensorQcBi B S hS Y).obj ((pullQc f).obj E')).map ((upperShriek c hXqc hXqs).map g) ≫
          sigma c hXqc hXqs E' G' =
      sigma c hXqc hXqs E G ≫
        (upperShriek c hXqc hXqs).map (((tensorQcBi B S hS X).map h).app G ≫
          ((tensorQcBi B S hS X).obj E').map g) :=
  sigma_eq c hXqc hXqs E' G' ▸ sigma_eq c hXqc hXqs E G ▸
  (Category.assoc _ _ _).symm.trans ((sigmaNat c hXqc hXqs).naturality (X := (E, G)) (Y := (E', G'))
    (h, g))

/-- **Lemma 2.24, `σ`, perfect clause** (`lem:neeman189`): for a compactification `c : f = p ∘ j`
of `f : Y ⟶ X`, `X` quasi-compact and quasi-separated, and `E, G ∈ D_qc(X)` with `E` perfect,
`σ(f,E,G) : Lf^*E ⊗^L f^!G ⟶ f^!(E ⊗^L G)` is an isomorphism. -/
theorem isIso_sigma_of_perf {Y X : AlgebraicSpaces B S hS} {f : Y ⟶ X} (c : Compactification f)
    (hXqc : IsQuasiCompactSpace B S hS X.1) (hXqs : IsQuasiSeparatedSpace X)
    (E G : (AlgebraicSpace.Dqc X).FullSubcategory) (hE : AlgebraicSpace.Perf X E.obj) :
    IsIso (sigma c hXqc hXqs E G) :=
  isIso_sigma_of_isIso_chi c hXqc hXqs (c.isQcqsHom_p hXqc hXqs) E G
    (isIso_chi_of_perf c.p (c.isQcqsHom_p hXqc hXqs) E G hE)

/-- **Lemma 2.24, the perfect clauses, in GL26's setting** (`lem:neeman189`): let `f : Y ⟶ X` be a
1-morphism of `(Sp/S)_{Noeth,sep,fp}`, `c : f = p ∘ j` a Nagata compactification defining `f^!`, and
`E, G ∈ D_qc(X)`.  If `E` is perfect, the bifunctorial maps
`χ(f,E,G) : Lf^*E ⊗^L f^×G ⟶ f^×(E ⊗^L G)` and `σ(f,E,G) : Lf^*E ⊗^L f^!G ⟶ f^!(E ⊗^L G)` are
isomorphisms.  The last clause of Lemma 2.24 (`σ(f,E,G)` invertible for all `E, G ∈ D_qc(X)` when
`f` is of finite tor-dimension) is `isIso_sigma_of_hasFiniteTorDimension`.

Source statement: Let $f\colon Y \to X$ be a morphism of algebraic spaces with $Y$ quasi-compact
quasi-separated and $X$ quasi-separated. Denote by $f^\times$ the right adjoint of
$\mathbf{R}f_\ast\colon D_{\operatorname{qc}}(Y) \to D_{\operatorname{qc}}(X)$ [Stacks, Tag 0E55].
Choose $E,G\in D_{\operatorname{qc}}(X)$. [...] If moreover $f$ is a $1$-morphism in
$(\operatorname{Sp}/S)_{Noeth,sep,fp}$, there exists a bifunctorial morphism \begin{displaymath}
\sigma(f,E,G)\colon \mathbf{L}f^\ast E \otimes^{\mathbf{L}} f^! G \to f^! (E\otimes^{\mathbf{L}} G).
\end{displaymath} If $E$ is perfect, then $\sigma(f,E,G)$ is an isomorphism.

The theorem includes the corresponding statement for `χ`. -/
@[paper GL26 "lem:neeman189" "(σ, E perfect)"]
theorem isIso_chi_and_isIso_sigma_of_perf {Y X : AlgebraicSpaces B S hS} {f : Y ⟶ X}
    (hf : IsNoethSepFpHom f) (c : Compactification f)
    (E G : (AlgebraicSpace.Dqc X).FullSubcategory)
    (hE : AlgebraicSpace.Perf X E.obj) :
    IsIso (chi f hf.isQcqsHom E G) ∧
      IsIso (sigma c hf.noetherian_target.1 hf.noetherian_target.2.1 E G) :=
  ⟨isIso_chi_of_perf f hf.isQcqsHom E G hE,
    isIso_sigma_of_perf c hf.noetherian_target.1 hf.noetherian_target.2.1 E G hE⟩

end DCAG.Duality

#print axioms DCAG.Duality.sigma_naturality
#print axioms DCAG.Duality.isIso_sigma_of_perf
#print axioms DCAG.Duality.isIso_chi_and_isIso_sigma_of_perf

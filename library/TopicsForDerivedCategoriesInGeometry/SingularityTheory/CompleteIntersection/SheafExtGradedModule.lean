/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import SchemeTheory.Schemes.Modules.GradedModuleOfOperators
public import TopicsForDerivedCategoriesInGeometry.SingularityTheory.CompleteIntersection.SheafExtAction
public import TopicsForDerivedCategoriesInGeometry.SingularityTheory.CompleteIntersection.SheafExtGradedModule.Defs

/-!
# The sheaves Ext as a graded module over $\operatorname{Sym}(\mathcal{V})$

Let $f \colon X \to \operatorname{Spec}(k)$ be flat, separated and locally of finite type over a
Noetherian ring, $\mathcal{V}$ the quasi-coherent module whose sections over an affine open
$\operatorname{Spec}(R)$ are $\operatorname{Ext}^2_{R \otimes_k R}(R, R)$ and $E, F \in
D^b_{\mathrm{coh}}(X)$.  The sheaves $\mathcal{E}xt^q(E, F)$, $q \in \mathbb{Z}$, form a graded
module over $\operatorname{Sym}_{\mathcal{O}_X}(\mathcal{V})$ with $\mathcal{V}$ in degree two. This
is the last claim of [Lan26l, Lemma 5.2].

## Main definitions

* `DCAG.CompleteIntersection.sheafExtSMul`: the action of the sections of $\mathcal{V}$ over
  an affine open subset.
* `DCAG.CompleteIntersection.sheafExtGradedModule`: the graded module.
* `DCAG.CompleteIntersection.hochschildSheafAffineEquiv`,
  `DCAG.CompleteIntersection.sheafExtAffineEquiv`: over an affine open subset $U =
  \operatorname{Spec}(R)$, the isomorphisms $\Gamma(U, \mathcal{V}) \cong \operatorname{Ext}^2_{R
  \otimes_k R}(R, R)$ and $\Gamma(U, \mathcal{E}xt^q(E, F)) \cong \operatorname{Hom}_{D(R)}(E_U,
  F_U[q])$.

## Main results

* `DCAG.CompleteIntersection.sheafExtGradedModule_smul_gen`: over affine open subsets the sections
  of $\mathcal{V}$ act by $u \mapsto u[2] \circ (\xi \otimes^{\mathbf{L}}_R E_U)$ for the class
  $\xi$ of the section ([Lan26l, Lemma 4.2]).
* `DCAG.CompleteIntersection.hochschildSheafAffineEquiv_restrict`,
  `DCAG.CompleteIntersection.sheafExtAffineEquiv_restrict`,
  `DCAG.CompleteIntersection.sheafExtAffineEquiv_smul_gen`: these isomorphisms are compatible with
  restriction and with the action, over all affine open subsets.

## References

* [Lan26l], Lemmas 4.2 and 5.2
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TensorProduct

universe u

attribute [local instance 10000] HasDerivedCategory.standard

noncomputable section

namespace DCAG.CompleteIntersection

variable {k : Type u} [CommRing k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))

/-- The chart `affineChart` is Mathlib's morphism `IsAffineOpen.fromSpec`. -/
theorem affineChart_eq_fromSpec {U : X.Opens} (hU : IsAffineOpen U) :
    affineChart hU = hU.fromSpec := rfl

/-- The charts of affine open subsets $U' \subseteq U$ are compatible. -/
theorem specMap_restrictionHom_comp {U U' : X.Opens} (hU : IsAffineOpen U) (hU' : IsAffineOpen U')
    (h : U' ≤ U) : Spec.map (restrictionHom h) ≫ affineChart hU = affineChart hU' := by
  rw [affineChart_eq_fromSpec, affineChart_eq_fromSpec]
  exact hU.map_fromSpec hU' (homOfLE h).op

/-- The chart of an affine open subset is a morphism over $\operatorname{Spec}(k)$. -/
theorem affineChart_comp {U : X.Opens} (hU : IsAffineOpen U) :
    letI := Scheme.sectionsAlgebra k f U
    affineChart hU ≫ f = Spec.map (CommRingCat.ofHom (algebraMap k Γ(X, U))) := by
  let := Scheme.sectionsAlgebra k f U
  rw [affineChart_eq_fromSpec,
    ← IsAffineOpen.SpecMap_appLE_fromSpec f (isAffineOpen_top _) hU le_top,
    IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv, ← Spec.map_comp]
  rfl

/-- The sections over an affine open subset $U$ are the sections over its chart `affineChart`. -/
def sectionsAffineEquiv {U : X.Opens} (hU : IsAffineOpen U) (N : X.Modules) :
    Γ(N, U) ≃ₗ[Γ(X, U)] (sectionsChart (affineChart hU)).obj N :=
  AddEquiv.toLinearEquiv
    (N.presheaf.mapIso (eqToIso hU.fromSpec_image_top).op).addCommGroupIsoToAddEquiv
    (smul_globalSectionsOver_restrictFunctor_fromSpec hU N)

/-- The isomorphism `sectionsAffineEquiv` is given by an equality of open subsets. -/
theorem sectionsAffineEquiv_apply {U : X.Opens} (hU : IsAffineOpen U) (N : X.Modules)
    (x : Γ(N, U)) : sectionsAffineEquiv hU N x =
      N.presheaf.map (homOfLE hU.fromSpec_image_top.le).op x := rfl

private lemma presheaf_map_map (N : X.Modules) {U V W V' : X.Opens} (f : V ≤ U) (g : W ≤ V)
    (f' : V' ≤ U) (g' : W ≤ V') (x : Γ(N, U)) :
    N.presheaf.map (homOfLE g).op (N.presheaf.map (homOfLE f).op x) =
      N.presheaf.map (homOfLE g').op (N.presheaf.map (homOfLE f').op x) :=
  (ConcreteCategory.congr_hom (N.presheaf.map_comp _ _).symm x).trans
    (ConcreteCategory.congr_hom (N.presheaf.map_comp (homOfLE f').op (homOfLE g').op) x)

/-- The isomorphism `sectionsAffineEquiv` is compatible with restriction. -/
theorem sectionsChartRestrict_sectionsAffineEquiv {U U' : X.Opens} (hU : IsAffineOpen U)
    (hU' : IsAffineOpen U') (h : U' ≤ U) (N : X.Modules) (x : Γ(N, U)) :
    sectionsChartRestrict (affineChart hU) (affineChart hU') (restrictionHom h)
        (specMap_restrictionHom_comp hU hU' h) N (sectionsAffineEquiv hU N x) =
      sectionsAffineEquiv hU' N (N.presheaf.map (homOfLE h).op x) := by
  rw [sectionsAffineEquiv_apply, sectionsAffineEquiv_apply]
  exact (sectionsChartRestrict_apply _ _ _ _ N _).trans (presheaf_map_map N _ _ _ _ x)

variable [IsNoetherianRing k] [LocallyOfFiniteType f] [IsSeparated f]
  (E F : DerivedCategory X.Modules)
  (hE : DerivedCategoryB.derivedCategoryBBounded (fun M : X.Modules ↦ M.IsCoherent) E)
  (hF : DerivedCategoryB.derivedCategoryBBounded (fun M : X.Modules ↦ M.IsCoherent) F)

/-- Let $U$ be an affine open subset of $X$ and $E, F \in D^b_{\mathrm{coh}}(X)$.  This is the
bilinear map $\Gamma(U, \mathcal{V}) \times \Gamma(U, \mathcal{E}xt^q(E, F)) \to \Gamma(U,
\mathcal{E}xt^{q + 2}(E, F))$ given by the action of [Lan26l, Lemma 4.2] (`lem:central`) through
(5.1) and (2.3): `sheafExtChartSMul` for the chart of $U$. -/
def sheafExtSMul {U : X.Opens} (hU : IsAffineOpen U) (q : ℤ) :
    Γ(hochschildSheaf f, U) →ₗ[Γ(X, U)] Γ(sheafExtModule E F q, U) →ₗ[Γ(X, U)]
      Γ(sheafExtModule E F (q + 2), U) :=
  haveI := LocallyOfFiniteType.isLocallyNoetherian f
  letI := Scheme.sectionsAlgebra k f U
  ((sectionsAffineEquiv hU (hochschildSheaf f)).arrowCongr
    ((sectionsAffineEquiv hU (sheafExtModule E F q)).arrowCongr
      (sectionsAffineEquiv hU (sheafExtModule E F (q + 2))))).symm
    (sheafExtChartSMul f (affineChart hU) (affineChart_comp f hU) E F hE hF q)

/-- The action `sheafExtSMul` is `sheafExtChartSMul` for the chart of $U$. -/
theorem sectionsAffineEquiv_sheafExtSMul {U : X.Opens} (hU : IsAffineOpen U) (q : ℤ) (v σ) :
    haveI := LocallyOfFiniteType.isLocallyNoetherian f
    letI := Scheme.sectionsAlgebra k f U
    sectionsAffineEquiv hU (sheafExtModule E F (q + 2)) (sheafExtSMul f E F hE hF hU q v σ) =
      sheafExtChartSMul f (affineChart hU) (affineChart_comp f hU) E F hE hF q
        (sectionsAffineEquiv hU (hochschildSheaf f) v)
        (sectionsAffineEquiv hU (sheafExtModule E F q) σ) := by
  rw [sheafExtSMul, LinearEquiv.apply_arrowCongr_arrowCongr_symm]

/-- The actions of two sections of $\mathcal{V}$ commute. -/
theorem sheafExtSMul_comm {U : X.Opens} (hU : IsAffineOpen U) (q : ℤ) (v w σ) :
    sheafExtSMul f E F hE hF hU (q + 2) v (sheafExtSMul f E F hE hF hU q w σ) =
      sheafExtSMul f E F hE hF hU (q + 2) w (sheafExtSMul f E F hE hF hU q v σ) := by
  have := LocallyOfFiniteType.isLocallyNoetherian f
  let := Scheme.sectionsAlgebra k f U
  apply (sectionsAffineEquiv hU (sheafExtModule E F (q + 2 + 2))).injective
  rw [sectionsAffineEquiv_sheafExtSMul, sectionsAffineEquiv_sheafExtSMul,
    sectionsAffineEquiv_sheafExtSMul, sectionsAffineEquiv_sheafExtSMul, sheafExtChartSMul_comm]

variable [Flat f]

/-- The action `sheafExtSMul` is compatible with restriction to a smaller affine open subset. -/
theorem sheafExtSMul_restrict {U U' : X.Opens} (hU : IsAffineOpen U) (hU' : IsAffineOpen U')
    (h : U' ≤ U) (q : ℤ) (v σ) :
    (sheafExtModule E F (q + 2)).presheaf.map (homOfLE h).op (sheafExtSMul f E F hE hF hU q v σ) =
      sheafExtSMul f E F hE hF hU' q ((hochschildSheaf f).presheaf.map (homOfLE h).op v)
        ((sheafExtModule E F q).presheaf.map (homOfLE h).op σ) := by
  have := LocallyOfFiniteType.isLocallyNoetherian f
  let := Scheme.sectionsAlgebra k f U
  let := Scheme.sectionsAlgebra k f U'
  let : Algebra Γ(X, U) Γ(X, U') := (X.presheaf.map (homOfLE h).op).hom.toAlgebra
  have : IsScalarTower k Γ(X, U) Γ(X, U') := Scheme.isScalarTower_sectionsAlgebra k f h
  have : Module.Flat k Γ(X, U) := Scheme.flat_sectionsAlgebra k f hU
  apply (sectionsAffineEquiv hU' (sheafExtModule E F (q + 2))).injective
  rw [sectionsAffineEquiv_sheafExtSMul, ← sectionsChartRestrict_sectionsAffineEquiv hU hU' h,
    ← sectionsChartRestrict_sectionsAffineEquiv hU hU' h,
    ← sectionsChartRestrict_sectionsAffineEquiv hU hU' h, sectionsAffineEquiv_sheafExtSMul,
    sectionsChartRestrict_sheafExtChartSMul f (affineChart hU) (affineChart_comp f hU)
    (affineChart hU') (affineChart_comp f hU') (specMap_restrictionHom_comp hU hU' h) E F hE hF q]

/-- The module $\mathcal{V}$ is quasi-coherent, being coherent. -/
instance instIsQuasicoherentHochschildSheaf :
    SheafOfModules.IsQuasicoherent (hochschildSheaf f : SheafOfModules.{u} X.ringCatSheaf) :=
  have := isCoherent_hochschildSheaf f
  SheafOfModules.isQuasicoherent_of_isCoherent _

/-- **Lemma 5.2** (`lem:global_hoch`), third claim.  Let $f \colon X \to \operatorname{Spec}(k)$ be
flat, separated and locally of finite type over a Noetherian ring $k$, and $E, F \in
D^b_{\mathrm{coh}}(X)$.  This is the graded module over $\operatorname{Sym}_{\mathcal{O}_X}(
\mathcal{V})$, with $\mathcal{V}$ in degree two, whose piece of degree $q$ is $\mathcal{E}xt^q(E,
F)$.  Over an affine open subset $U = \operatorname{Spec}(R)$ it is the module over
$\operatorname{Sym}_R(\Gamma(U, \mathcal{V}))$ of [Lan26l, Lemma 4.2] (`lem:central`), through (5.1)
and (2.3) (`sheafExtGradedModule_smul_gen`); these actions are compatible with restriction to
principal open subsets, and glue.

Source statement: Let $X$ be a proper $k$-scheme. Denote by $\Delta\colon X\to X\times_k X$ the
diagonal. [...] For every $E,F\in D^b_{\operatorname{coh}}(X)$, the graded $\mathcal{O}_X$-module
$\oplus_{q\in\mathbb{Z}}\operatorname{\mathcal{E}\!\mathit{xt}}^q(E,F)$ is a graded module over
$\operatorname{Sym}_{\mathcal{O}_X}(\mathcal{V})$ where $\mathcal{V}$ is placed in degree two.

The printed statement is the case of a proper scheme over a field $k$. -/
@[paper Lan26l "lem:global_hoch" "(third claim)"]
def sheafExtGradedModule : SheafOfModules.GradedModule.{u, u, u}
    (Scheme.Modules.symmetricAlgebra X (hochschildSheaf f)).doubleDegrees :=
  Scheme.Modules.gradedModuleOfSectionOperators (hochschildSheaf f) (M := sheafExtModule E F)
    (sheafExtSMul f E F hE hF) (sheafExtSMul_comm f E F hE hF)
    (fun hU s ↦ sheafExtSMul_restrict f E F hE hF hU (hU.basicOpen s) (X.basicOpen_le s))

/-- The graded module $\bigoplus_q \mathcal{E}xt^q(E, F)$ is the one glued from the actions of
$\operatorname{Sym}(\Gamma(U, \mathcal{V}))$ on the sections over the affine open subsets $U$. -/
theorem sheafExtGradedModule_eq : sheafExtGradedModule f E F hE hF =
    Scheme.Modules.gradedModuleOfSectionOperators (hochschildSheaf f) (M := sheafExtModule E F)
      (sheafExtSMul f E F hE hF) (sheafExtSMul_comm f E F hE hF)
      (fun hU s ↦ sheafExtSMul_restrict f E F hE hF hU (hU.basicOpen s) (X.basicOpen_le s)) :=
  rfl

/-- The piece of degree $q$ of `sheafExtGradedModule` is $\mathcal{E}xt^q(E, F)$. -/
theorem sheafExtGradedModule_piece (q : ℤ) :
    (sheafExtGradedModule f E F hE hF).piece q = sheafExtModule E F q :=
  Scheme.Modules.gradedModuleOfSectionOperators_piece (hochschildSheaf f) (M := sheafExtModule E F)
    (sheafExtSMul f E F hE hF) (sheafExtSMul_comm f E F hE hF)
    (fun hU s ↦ sheafExtSMul_restrict f E F hE hF hU (hU.basicOpen s) (X.basicOpen_le s)) q

/-- In `sheafExtGradedModule` a section $v$ of $\mathcal{V}$ over an affine open subset $U$ acts on
the sections of $\mathcal{E}xt^q(E, F)$ as the class $\xi \in \operatorname{Ext}^2_{R \otimes_k
R}(R, R)$ of $v$ does on $\operatorname{Ext}^q_R(E_U, F_U)$: the action is `sheafExtSMul`. -/
theorem sheafExtGradedModule_smul_gen (q : ℤ) {U : X.Opens} (hU : IsAffineOpen U)
    (v : Γ(hochschildSheaf f, U)) (x : Γ(sheafExtModule E F q, U)) :
    (sheafExtGradedModule f E F hE hF).smul q 2 (op U) x
        ((symmetricAlgebraGenTwo (hochschildSheaf f)).val.app (op U) v) =
      sheafExtSMul f E F hE hF hU q v x :=
  Scheme.Modules.gradedModuleOfSectionOperators_smul_gen (hochschildSheaf f)
    (M := sheafExtModule E F)
    (sheafExtSMul f E F hE hF) (sheafExtSMul_comm f E F hE hF)
    (fun hU s ↦ sheafExtSMul_restrict f E F hE hF hU (hU.basicOpen s) (X.basicOpen_le s)) q hU v x

/-! ### The sections over affine open subsets as groups Ext -/

open ModuleCat.Algebra

omit [Flat f] in
/-- The isomorphism (5.1) of [Lan26l, Lemma 5.2] (`lem:global_hoch`) for an affine open subset $U$
of $X$ and $R = \Gamma(U, \mathcal{O}_X)$: $\Gamma(U, \mathcal{V}) \cong
\operatorname{Ext}^2_{R \otimes_k R}(R, R)$. -/
def hochschildSheafAffineEquiv {U : X.Opens} (hU : IsAffineOpen U) :
    letI := Scheme.sectionsAlgebra k f U
    Γ(hochschildSheaf f, U) ≃ₗ[Γ(X, U)]
      Abelian.Ext (diagonalModule k Γ(X, U)) (diagonalModule k Γ(X, U)) 2 :=
  letI := Scheme.sectionsAlgebra k f U
  (sectionsAffineEquiv hU (hochschildSheaf f)).trans
    (sectionsHochschildSheafEquiv f (affineChart hU) (affineChart_comp f hU))

omit [Flat f] in
/-- Let `X` be separated and locally of finite type over a Noetherian ring `k`. Over an affine open
subset `U` of `X` with ring of sections `R`, the identification of the sections of the second
Hochschild cohomology sheaf with `Ext²` over `R ⊗[k] R` of `R` with itself is the restriction to the
affine chart of `U`, followed by the identification of the global sections on this chart. -/
theorem hochschildSheafAffineEquiv_apply {U : X.Opens} (hU : IsAffineOpen U)
    (v : Γ(hochschildSheaf f, U)) :
    letI := Scheme.sectionsAlgebra k f U
    hochschildSheafAffineEquiv f hU v = sectionsHochschildSheafEquiv f (affineChart hU)
      (affineChart_comp f hU) (sectionsAffineEquiv hU (hochschildSheaf f) v) := by
  rw [hochschildSheafAffineEquiv, LinearEquiv.trans_apply]

/-- The isomorphism (2.3) of [Lan26l] for an affine open subset $U$ of $X$ and
$R = \Gamma(U, \mathcal{O}_X)$: $\Gamma(U, \mathcal{E}xt^q(E, F)) \cong
\operatorname{Ext}^q_R(E_U, F_U)$. -/
def sheafExtAffineEquiv [IsLocallyNoetherian X] {U : X.Opens} (hU : IsAffineOpen U) (q : ℤ) :
    Γ(sheafExtModule E F q, U) ≃ₗ[Γ(X, U)]
      ((derivedSectionsChart (affineChart hU)).obj E ⟶
        ((derivedSectionsChart (affineChart hU)).obj F)⟦q⟧) :=
  (sectionsAffineEquiv hU (sheafExtModule E F q)).trans
    (globalSectionsDerivedSheafExtLinearEquiv E F hE hF (.of Γ(X, U)) (affineChart hU) q)

/-- Over an affine open subset `U` of a locally Noetherian scheme `X`, and for `E` and `F` in
`D^b_coh(X)`, the identification `sheafExtAffineEquiv` of the sections of the sheaf `Ext` in degree
`q` with the morphisms from `E_U` to `F_U⟦q⟧` in the derived category of the ring of sections over
`U` is the restriction to the affine chart of `U`, followed by the identification of the global
sections of the sheaf `Ext` on this chart. -/
theorem sheafExtAffineEquiv_apply [IsLocallyNoetherian X] {U : X.Opens} (hU : IsAffineOpen U)
    (q : ℤ) (x : Γ(sheafExtModule E F q, U)) :
    sheafExtAffineEquiv E F hE hF hU q x = globalSectionsDerivedSheafExtLinearEquiv E F hE hF
      (.of Γ(X, U)) (affineChart hU) q (sectionsAffineEquiv hU (sheafExtModule E F q) x) := by
  rw [sheafExtAffineEquiv, LinearEquiv.trans_apply]

/-- In `sheafExtGradedModule` a section $v$ of $\mathcal{V}$ over an affine open subset $U$ acts by
$u \mapsto u[2] \circ (\xi \otimes^{\mathbf{L}} E_U)$ for the class $\xi$ of $v$. -/
theorem sheafExtAffineEquiv_smul_gen (q : ℤ) {U : X.Opens} (hU : IsAffineOpen U)
    (v : Γ(hochschildSheaf f, U)) (x : Γ(sheafExtModule E F q, U)) :
    haveI := LocallyOfFiniteType.isLocallyNoetherian f
    letI := Scheme.sectionsAlgebra k f U
    sheafExtAffineEquiv E F hE hF hU (q + 2) ((sheafExtGradedModule f E F hE hF).smul q 2 (op U) x
        ((symmetricAlgebraGenTwo (hochschildSheaf f)).val.app (op U) v)) =
      diagonalExtOperator (hochschildSheafAffineEquiv f hU v)
          ((derivedSectionsChart (affineChart hU)).obj E) ≫
        (sheafExtAffineEquiv E F hE hF hU q x)⟦(2 : ℤ)⟧' ≫
          (shiftFunctorAdd' (DerivedCategory (ModuleCat.{u} Γ(X, U))) q 2 (q + 2) rfl).inv.app
            ((derivedSectionsChart (affineChart hU)).obj F) := by
  have := LocallyOfFiniteType.isLocallyNoetherian f
  let := Scheme.sectionsAlgebra k f U
  rw [sheafExtGradedModule_smul_gen f E F hE hF q hU v x, sheafExtAffineEquiv_apply,
    sheafExtAffineEquiv_apply, hochschildSheafAffineEquiv_apply, sectionsAffineEquiv_sheafExtSMul]
  exact (equiv_sheafExtChartSMul f (affineChart hU) (affineChart_comp f hU) E F hE hF q _ _).trans
    (diagonalExtSMul_apply _ _ q _ _)

omit [Flat f] in
/-- The isomorphism (5.1) of [Lan26l, Lemma 5.2] (`lem:global_hoch`) is compatible with restriction
to a smaller affine open subset. -/
theorem hochschildSheafAffineEquiv_restrict {U U' : X.Opens} (hU : IsAffineOpen U)
    (hU' : IsAffineOpen U') (h : U' ≤ U) (v : Γ(hochschildSheaf f, U)) :
    letI := Scheme.sectionsAlgebra k f U
    letI := Scheme.sectionsAlgebra k f U'
    letI := (X.presheaf.map (homOfLE h).op).hom.toAlgebra
    haveI := Scheme.isScalarTower_sectionsAlgebra k f h
    (hochschildSheafAffineEquiv f hU v).hom ≫
        (diagonalSquareMap k Γ(X, U) Γ(X, U'))⟦(2 : ℤ)⟧' =
      diagonalSquareMap k Γ(X, U) Γ(X, U') ≫
        (tensorRestrict k Γ(X, U) Γ(X, U')).mapDerivedCategory.map (hochschildSheafAffineEquiv f hU'
          ((hochschildSheaf f).presheaf.map (homOfLE h).op v)).hom ≫
        ((tensorRestrict k Γ(X, U) Γ(X, U')).mapDerivedCategory.commShiftIso
          (2 : ℤ)).hom.app _ := by
  let := Scheme.sectionsAlgebra k f U
  let := Scheme.sectionsAlgebra k f U'
  let := (X.presheaf.map (homOfLE h).op).hom.toAlgebra
  have := Scheme.isScalarTower_sectionsAlgebra k f h
  rw [hochschildSheafAffineEquiv_apply, hochschildSheafAffineEquiv_apply,
    ← sectionsChartRestrict_sectionsAffineEquiv hU hU' h]
  have key := sectionsHochschildSheafEquiv_restrict f (affineChart hU) (affineChart_comp f hU)
    (affineChart hU') (affineChart_comp f hU') (specMap_restrictionHom_comp hU hU' h)
      (sectionsAffineEquiv hU (hochschildSheaf f) v)
  convert key using 3

/-- The isomorphism $\Gamma(U, \mathcal{E}xt^q(E, F)) \cong \operatorname{Hom}(E_U, F_U[q])$ is
compatible with restriction to a smaller affine open subset: if $\sigma \in \Gamma(U,
\mathcal{E}xt^q(E, F))$ corresponds to $u \colon E_U \to F_U[q]$ and its restriction to $U'$ to $u'
\colon E_{U'} \to F_{U'}[q]$, then $u$ and $u'$ commute with the restrictions $E_U \to E_{U'}$ and
$F_U \to F_{U'}$. -/
theorem sheafExtAffineEquiv_restrict [IsLocallyNoetherian X] {U U' : X.Opens} (hU : IsAffineOpen U)
    (hU' : IsAffineOpen U') (h : U' ≤ U) (q : ℤ) (x : Γ(sheafExtModule E F q, U)) :
    derivedSectionsChartRestrict (affineChart hU) (affineChart hU') (restrictionHom h)
          (specMap_restrictionHom_comp hU hU' h) E ≫
        (ModuleCat.restrictScalars.{u, u, u} (restrictionHom h).hom).mapDerivedCategory.map
          (sheafExtAffineEquiv E F hE hF hU' q
            ((sheafExtModule E F q).presheaf.map (homOfLE h).op x)) ≫
        ((ModuleCat.restrictScalars.{u, u, u}
          (restrictionHom h).hom).mapDerivedCategory.commShiftIso q).hom.app _ =
      sheafExtAffineEquiv E F hE hF hU q x ≫
        (derivedSectionsChartRestrict (affineChart hU) (affineChart hU') (restrictionHom h)
          (specMap_restrictionHom_comp hU hU' h) F)⟦q⟧' := by
  rw [sheafExtAffineEquiv_apply, sheafExtAffineEquiv_apply,
    ← sectionsChartRestrict_sectionsAffineEquiv hU hU' h]
  exact derivedSectionsChartRestrict_comp_map_sheafExt (affineChart hU) (affineChart hU')
    (restrictionHom h) (specMap_restrictionHom_comp hU hU' h) E F hE hF q
      (sectionsAffineEquiv hU (sheafExtModule E F q) x)

end DCAG.CompleteIntersection

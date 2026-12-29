/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Morphisms/FiniteLocallyFree/Norm.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.ResidueField
public import Mathlib.Topology.Sheaves.SheafCondition.Sites
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.CohomologyOfSchemes.AffinePushforward.Basic
public import SchemeTheory.MorphismsOfSchemes.FiniteLocallyFree.BaseChange
public import SchemeTheory.MorphismsOfSchemes.FiniteLocallyFreeOfRank
public import Preliminaries.CommutativeAlgebra.Norm.Projective
import SchemeTheory.MorphismsOfSchemes.FiniteLocallyFree.RankSections
public import SchemeTheory.MorphismsOfSchemes.AffineQcohPushforward.Basic

/-!
# The norm of a finite locally free morphism

Following Stacks Section 0BCX, a *norm of degree `d`* for a finite morphism `π : X ⟶ Y` is a
multiplicative map of sheaves `Norm_π : π_* 𝒪_X ⟶ 𝒪_Y` such that the composite with `π^♯` is
`g ↦ g ^ d`, and such that the norm of a section vanishing at a point of `X` vanishes at its
image in `Y`.

Stacks Tag 0BD2 constructs such a norm for every finite locally free morphism of degree
`d ≥ 1`: on an affine open `V` of `Y` over which `π_* 𝒪_X` is free, a section `f` of `𝒪_X` over
`π ⁻¹ V` gives an endomorphism of that free module by multiplication, and `Norm_π(f)` is its
determinant. Because the pushforward is only *locally* free, the construction here uses the
determinant of a finite projective module, `Algebra.projectiveNorm`, which needs no basis
and therefore glues directly.

## Main definitions

* `DCAG.Norm.MorphismNormMap` is a multiplicative map of sheaves preserving pointwise
  vanishing, i.e. the unnamed notion of Stacks Section 0BCX without the degree condition.
* `DCAG.Norm.IsDeterminantNorm` says that a norm map is given by the determinant of
  multiplication on every affine open trivialising the algebra, and
  `DCAG.Norm.DeterminantNorm` bundles that with the degree condition at every constant rank.
* `DCAG.Norm.affineLocalNorm` is the norm on an affine open, and `DCAG.Norm.normApp` is its
  extension to all opens.

## Main results

* `DCAG.Norm.finiteLocallyFreeNormOfRank` specialises it to a norm of degree `d` for a
  morphism of positive constant rank `d`, which is Stacks Tag 0BD2.
* `DCAG.Norm.module_finite_and_projective_sections` and
  `DCAG.Norm.rankAtStalk_sections`: the sections of `𝒪_X` over `π ⁻¹ V`, for `V` an affine
  open of `Y`, are a finite projective `Γ(Y, V)`-algebra, of rank the degree of `π`.

## Implementation notes

The norm is built on affine opens and extended by
`TopCat.Sheaf.restrictHomEquivHom` along the basis of affine opens, since the target of the
norm is a sheaf of commutative monoids. Multiplicativity is therefore automatic, and the
extension is characterised on affine opens by `DCAG.Norm.normApp_affine`; every statement
about `normApp` on a general open is reduced to affine opens by
`DCAG.Norm.section_eq_of_affine_restrictions`.

Compatibility with base change is proved first on a pair of affine opens, where the relevant
square of rings is a pushout — Mathlib's `AlgebraicGeometry.isIso_pushoutSection_of_isAffineOpen`
— so that the algebraic base-change formula `Algebra.projectiveNorm_baseChange` applies.
The functoriality in the two opens is written with `AlgebraicGeometry.Scheme.Hom.appLE`, because
the two inverse-image opens are only propositionally equal.

Restriction compatibility of `affineLocalNorm` is the base-change statement for the identity
square, which avoids a second gluing argument.

## References

* [Stacks Project, Section 0BCX](https://stacks.math.columbia.edu/tag/0BCX)
* [Stacks Project, Tag 0BD2](https://stacks.math.columbia.edu/tag/0BD2)
* [Stacks Project, Tag 02KA](https://stacks.math.columbia.edu/tag/02KA)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open scoped TensorProduct

universe u

namespace DCAG.Norm

/-! ### Norms of a morphism of schemes, after Stacks Section 0BCX -/

/-- A multiplicative map from the direct image of the source's structure sheaf to the target's
structure sheaf, compatible with restriction and preserving vanishing in residue fields. No
degree is specified, which allows determinant norms of varying or zero rank. -/
structure MorphismNormMap {X Y : Scheme.{u}} (f : X ⟶ Y) where
  /-- The norm on sections over an open subset of the target. -/
  app (U : Y.Opens) : Γ(X, f ⁻¹ᵁ U) →* Γ(Y, U)
  /-- Norms commute with restriction to smaller open subsets. -/
  naturality {U V : Y.Opens} (i : V ⟶ U) (s : Γ(X, f ⁻¹ᵁ U)) :
    app V (X.presheaf.map ((Opens.map f.base).map i).op s) =
      Y.presheaf.map i.op (app U s)
  /-- If a section vanishes at a point, its norm vanishes at the image point. -/
  app_eq_zero_at_image {U : Y.Opens} (s : Γ(X, f ⁻¹ᵁ U)) (x : X)
      (hx : f x ∈ U) (hs : X.evaluation (f ⁻¹ᵁ U) x hx s = 0) :
    Y.evaluation U (f x) hx (app U s) = 0

/-! ### Sections of the structure sheaf over an affine open of the target -/

/-- For a finite locally free morphism `f : X ⟶ Y` and an affine open `U` of `Y`, the sections
of `𝒪_X` over `f ⁻¹ᵁ U` form a finite projective module over `Γ(Y, U)`. -/
theorem module_finite_and_projective_sections {X Y : Scheme.{u}} (f : X ⟶ Y)
    [DCAG.Morphisms.IsFiniteLocallyFree f] (U : Y.affineOpens) :
    letI := (f.app U.1).hom.toAlgebra
    Module.Finite Γ(Y, U.1) Γ(X, f ⁻¹ᵁ (U : Y.Opens)) ∧
      Module.Projective Γ(Y, U.1) Γ(X, f ⁻¹ᵁ (U : Y.Opens)) := by
  let := (f.app U.1).hom.toAlgebra
  let : (SheafOfModules.unit X.ringCatSheaf).IsQuasicoherent :=
    DCAG.AlgebraicGeometry.AffineQcohPushforward.isQuasicoherent_unit X
  let : (DCAG.Morphisms.pushforwardStructureSheaf f).IsQuasicoherent :=
    DCAG.AlgebraicGeometry.AffinePushforward.pushforward_isQuasicoherent_of_isAffineHom f _
  have h := AlgebraicGeometry.SheafOfModules.module_finite_and_projective_sections
    (DCAG.Morphisms.pushforwardStructureSheaf f) U
  exact ⟨h.1, h.2⟩

/-- For a finite locally free morphism `f : X ⟶ Y` of rank `d` and an affine open `U` of `Y`,
the sections of `𝒪_X` over `f ⁻¹ᵁ U` form a `Γ(Y, U)`-module of rank `d` at every prime. -/
theorem rankAtStalk_sections {X Y : Scheme.{u}} (f : X ⟶ Y) (d : ℕ)
    [DCAG.Morphisms.IsFiniteLocallyFreeOfRank f d] (U : Y.affineOpens) :
    letI := (f.app U.1).hom.toAlgebra
    ∀ p : PrimeSpectrum Γ(Y, U.1),
      Module.rankAtStalk Γ(X, f ⁻¹ᵁ (U : Y.Opens)) p = d := by
  let := (f.app U.1).hom.toAlgebra
  let : (SheafOfModules.unit X.ringCatSheaf).IsQuasicoherent :=
    DCAG.AlgebraicGeometry.AffineQcohPushforward.isQuasicoherent_unit X
  let : IsAffineHom f := inferInstance
  let : (DCAG.Morphisms.pushforwardStructureSheaf f).IsQuasicoherent :=
    DCAG.AlgebraicGeometry.AffinePushforward.pushforward_isQuasicoherent_of_isAffineHom f _
  exact AlgebraicGeometry.SheafOfModules.rankAtStalk_sections
    (DCAG.Morphisms.pushforwardStructureSheaf f) d U

/-! ### The norm on an affine open -/

/-- The norm of a finite locally free morphism on an affine open of the target: the determinant
of multiplication on the finite projective algebra of sections. -/
@[ega "II 6.5.5" "special case", sga "3 V 4.1.1" "more general"]
def affineLocalNorm {X Y : Scheme.{u}} (f : X ⟶ Y)
    [DCAG.Morphisms.IsFiniteLocallyFree f] (U : Y.affineOpens) :
    Γ(X, f ⁻¹ᵁ (U : Y.Opens)) →* Γ(Y, U.1) := by
  let := (f.app U.1).hom.toAlgebra
  let := (module_finite_and_projective_sections f U).1
  let := (module_finite_and_projective_sections f U).2
  exact Algebra.projectiveNorm Γ(Y, U.1)

/-- On an affine open over which the algebra of sections is free, the norm is the determinant of
multiplication in Mathlib's sense, `Algebra.norm`. -/
theorem affineLocalNorm_eq_norm_of_free {X Y : Scheme.{u}} (f : X ⟶ Y)
    [DCAG.Morphisms.IsFiniteLocallyFree f] (U : Y.affineOpens) :
    letI := (f.app U.1).hom.toAlgebra
    ∀ (_ : Module.Free Γ(Y, U.1) Γ(X, f ⁻¹ᵁ (U : Y.Opens)))
      (_ : Module.Finite Γ(Y, U.1) Γ(X, f ⁻¹ᵁ (U : Y.Opens)))
      (s : Γ(X, f ⁻¹ᵁ (U : Y.Opens))),
      affineLocalNorm f U s = Algebra.norm Γ(Y, U.1) s := by
  let := (f.app U.1).hom.toAlgebra
  let := (module_finite_and_projective_sections f U).1
  let := (module_finite_and_projective_sections f U).2
  intro _ _ s
  change Algebra.projectiveNorm Γ(Y, U.1) s = _
  exact Algebra.projectiveNorm_eq_norm_of_free _ s

/-- The norm on affine opens is compatible with an arbitrary base change. -/
theorem affineLocalNorm_baseChange {X Y X' Y' : Scheme.{u}} (f : X ⟶ Y) (f' : X' ⟶ Y')
    (g' : X' ⟶ X) (g : Y' ⟶ Y)
    [DCAG.Morphisms.IsFiniteLocallyFree f] [DCAG.Morphisms.IsFiniteLocallyFree f']
    (sq : IsPullback g' f' f g) (U : Y.affineOpens) (V : Y'.affineOpens)
    (hV : V.1 ≤ g ⁻¹ᵁ U.1) (s : Γ(X, f ⁻¹ᵁ U.1)) :
    affineLocalNorm f' V (g'.appLE (f ⁻¹ᵁ U.1) (f' ⁻¹ᵁ V.1) (by
      intro x hx
      change f (g' x) ∈ U.1
      rw [← Scheme.Hom.comp_apply, sq.w, Scheme.Hom.comp_apply]
      exact hV hx) s) = g.appLE U.1 V.1 hV (affineLocalNorm f U s) := by
  have heq : f' ⁻¹ᵁ V.1 = g' ⁻¹ᵁ (f ⁻¹ᵁ U.1) ⊓ f' ⁻¹ᵁ V.1 := by
    refine (inf_eq_right.mpr ?_).symm
    intro x hx
    change f (g' x) ∈ U.1
    rw [← Scheme.Hom.comp_apply, sq.w, Scheme.Hom.comp_apply]
    exact hV hx
  have hpush := (isIso_pushoutSection_iff sq hV le_rfl heq).mp
    (isIso_pushoutSection_of_isAffineOpen sq hV le_rfl heq U.2 V.2 (U.2.preimage f))
  simp only [Scheme.Hom.appLE_eq_app] at hpush
  let := (f.app U.1).hom.toAlgebra
  let := (f'.app V.1).hom.toAlgebra
  let := (module_finite_and_projective_sections f U).1
  let := (module_finite_and_projective_sections f U).2
  let := (module_finite_and_projective_sections f' V).1
  let := (module_finite_and_projective_sections f' V).2
  exact Algebra.projectiveNorm_pushout _ _ _ _ hpush s

/-- The norm on affine opens commutes with restriction. -/
theorem affineLocalNorm_naturality {X Y : Scheme.{u}} (f : X ⟶ Y)
    [DCAG.Morphisms.IsFiniteLocallyFree f]
    (U V : Y.affineOpens) (i : V.1 ⟶ U.1) (s : Γ(X, f ⁻¹ᵁ U.1)) :
    affineLocalNorm f V (X.presheaf.map ((Opens.map f.base).map i).op s) =
      Y.presheaf.map i.op (affineLocalNorm f U s) := by
  have sq : IsPullback (𝟙 X) f f (𝟙 Y) := .of_horiz_isIso ⟨by simp⟩
  have h := affineLocalNorm_baseChange f f (𝟙 X) (𝟙 Y) sq U V i.le s
  simp only [Scheme.Hom.appLE, Scheme.Hom.id_app] at h
  convert h using 1 <;> congr 2

/-! ### Extension to all opens -/

/-- The norm as a map of sheaves of commutative monoids, obtained by extending
`DCAG.Norm.affineLocalNorm` along the basis of affine opens. -/
def normPresheafMap {X Y : Scheme.{u}} (f : X ⟶ Y) [DCAG.Morphisms.IsFiniteLocallyFree f] :
    (Opens.map f.base).op ⋙ X.presheaf ⋙ forget₂ CommRingCat CommMonCat ⟶
      Y.presheaf ⋙ forget₂ CommRingCat CommMonCat := by
  let F := (Opens.map f.base).op ⋙ X.presheaf ⋙ forget₂ CommRingCat CommMonCat
  let G := (sheafCompose _ (forget₂ CommRingCat CommMonCat)).obj Y.sheaf
  let B : Y.affineOpens → Y.Opens := Subtype.val
  let α : (inducedFunctor B).op ⋙ F ⟶ (inducedFunctor B).op ⋙ G.obj :=
    { app U := CommMonCat.ofHom (affineLocalNorm f U.unop)
      naturality := by
        intro U V i
        ext s
        exact affineLocalNorm_naturality f U.unop V.unop i.unop.hom s }
  exact TopCat.Sheaf.restrictHomEquivHom F G
    (by simpa [B, Subtype.range_coe_subtype] using Y.isBasis_affineOpens) α

/-- On an affine open `U`, the component of `normPresheafMap f` at `U` is
`affineLocalNorm f U`. -/
theorem normPresheafMap_affine {X Y : Scheme.{u}} (f : X ⟶ Y)
    [DCAG.Morphisms.IsFiniteLocallyFree f] (U : Y.affineOpens) :
    (normPresheafMap f).app (op U.1) = CommMonCat.ofHom (affineLocalNorm f U) := by
  apply TopCat.Sheaf.extend_hom_app

/-- The norm of a finite locally free morphism on an arbitrary open of the target. -/
def normApp {X Y : Scheme.{u}} (f : X ⟶ Y) [DCAG.Morphisms.IsFiniteLocallyFree f]
    (U : Y.Opens) : Γ(X, f ⁻¹ᵁ U) →* Γ(Y, U) :=
  ((normPresheafMap f).app (op U)).hom

/-- On an affine open `U`, `normApp f U` agrees with `affineLocalNorm f U`. -/
theorem normApp_affine {X Y : Scheme.{u}} (f : X ⟶ Y)
    [DCAG.Morphisms.IsFiniteLocallyFree f] (U : Y.affineOpens)
    (s : Γ(X, f ⁻¹ᵁ U.1)) : normApp f U.1 s = affineLocalNorm f U s := by
  unfold normApp
  rw [normPresheafMap_affine]
  rfl

/-- The norm `normApp f` commutes with restriction along an inclusion of opens `V ⟶ U`. -/
theorem normApp_naturality {X Y : Scheme.{u}} (f : X ⟶ Y)
    [DCAG.Morphisms.IsFiniteLocallyFree f] {U V : Y.Opens} (i : V ⟶ U)
    (s : Γ(X, f ⁻¹ᵁ U)) :
    normApp f V (X.presheaf.map ((Opens.map f.base).map i).op s) =
      Y.presheaf.map i.op (normApp f U s) :=
  congr($((normPresheafMap f).naturality i.op) s)

/-- Every point of an open lies in an affine open contained in it. -/
private theorem exists_affineOpen_mem_le {Y : Scheme.{u}} {U : Y.Opens} {y : Y} (hy : y ∈ U) :
    ∃ W : {W : Y.affineOpens // W.1 ≤ U}, y ∈ W.1.1 := by
  obtain ⟨_, ⟨W, hW, rfl⟩, hyW, hWU⟩ :=
    Y.isBasis_affineOpens.exists_subset_of_mem_open hy U.isOpen
  exact ⟨⟨⟨W, hW⟩, hWU⟩, hyW⟩

/-- Two sections of the structure sheaf agreeing on every affine open contained in their domain
are equal. -/
theorem section_eq_of_affine_restrictions {Y : Scheme.{u}} (U : Y.Opens) (s t : Γ(Y, U))
    (h : ∀ (V : Y.affineOpens) (i : V.1 ⟶ U),
      Y.presheaf.map i.op s = Y.presheaf.map i.op t) : s = t := by
  refine Y.sheaf.eq_of_locally_eq' (fun V : {V : Y.affineOpens // V.1 ≤ U} ↦ V.1.1) U
    (fun V ↦ homOfLE V.2) (fun x hx ↦ Opens.mem_iSup.mpr (exists_affineOpen_mem_le hx)) s t
    fun V ↦ h V.1 (homOfLE V.2)

/-! ### The three defining properties -/

/-- If a section `s` over `f ⁻¹ᵁ U` vanishes at a point `x`, then on an affine open `U` its norm
`affineLocalNorm f U s` vanishes at `f x`. -/
theorem affineLocalNorm_eq_zero_at_image {X Y : Scheme.{u}} (f : X ⟶ Y)
    [DCAG.Morphisms.IsFiniteLocallyFree f] (U : Y.affineOpens)
    (s : Γ(X, f ⁻¹ᵁ U.1)) (x : X) (hx : f x ∈ U.1)
    (hs : X.evaluation (f ⁻¹ᵁ U.1) x hx s = 0) :
    Y.evaluation U.1 (f x) hx (affineLocalNorm f U s) = 0 := by
  let := (f.app U.1).hom.toAlgebra
  let := (module_finite_and_projective_sections f U).1
  let := (module_finite_and_projective_sections f U).2
  exact Algebra.projectiveNorm_eq_zero_of_field_hom _
    (Y.evaluation U.1 (f x) hx).hom (X.evaluation (f ⁻¹ᵁ U.1) x hx).hom
    (f.residueFieldMap x).hom
    (congrArg CommRingCat.Hom.hom (Scheme.evaluation_naturality f x hx).symm) s hs

/-- Evaluating the restriction of a section to `V` at a point of `V` equals evaluating the section
itself at that point. -/
theorem evaluation_restrict {X : Scheme.{u}} {U V : X.Opens}
    (i : V ⟶ U) (x : X) (hx : x ∈ V) (s : Γ(X, U)) :
    X.evaluation V x hx (X.presheaf.map i.op s) = X.evaluation U x (i.le hx) s := by
  change (X.presheaf.germ V x hx ≫ X.residue x) (X.presheaf.map i.op s) = _
  rw [← ConcreteCategory.comp_apply, ← Category.assoc, TopCat.Presheaf.germ_res]
  rfl

/-- If a section `s` over `f ⁻¹ᵁ U` vanishes at a point `x`, then its norm `normApp f U s` vanishes
at `f x`. -/
theorem normApp_eq_zero_at_image {X Y : Scheme.{u}} (f : X ⟶ Y)
    [DCAG.Morphisms.IsFiniteLocallyFree f] {U : Y.Opens} (s : Γ(X, f ⁻¹ᵁ U)) (x : X)
    (hx : f x ∈ U) (hs : X.evaluation (f ⁻¹ᵁ U) x hx s = 0) :
    Y.evaluation U (f x) hx (normApp f U s) = 0 := by
  obtain ⟨⟨V, hVU⟩, hxV⟩ := exists_affineOpen_mem_le hx
  rw [← evaluation_restrict (homOfLE hVU) (f x) hxV, ← normApp_naturality, normApp_affine f V]
  exact affineLocalNorm_eq_zero_at_image f V _ x hxV
    ((evaluation_restrict ((Opens.map f.base).map (homOfLE hVU)) x hxV s).trans hs)

/-- For `f` finite locally free of constant rank `d` and an affine open `U`, the norm of the
pullback `f.app U s` of a section `s` is `s ^ d`. -/
theorem affineLocalNorm_pullback {X Y : Scheme.{u}} (f : X ⟶ Y)
    [DCAG.Morphisms.IsFiniteLocallyFree f] (d : ℕ)
    [DCAG.Morphisms.IsFiniteLocallyFreeOfRank f d] (U : Y.affineOpens) (s : Γ(Y, U.1)) :
    affineLocalNorm f U (f.app U.1 s) = s ^ d := by
  let := (f.app U.1).hom.toAlgebra
  let := (module_finite_and_projective_sections f U).1
  let := (module_finite_and_projective_sections f U).2
  exact Algebra.projectiveNorm_algebraMap_of_rankAtStalk
    (R := Γ(Y, U.1)) (A := Γ(X, f ⁻¹ᵁ U.1)) (rankAtStalk_sections f d U) s

/-- For `f` finite locally free of constant rank `d`, the norm of the pullback `f.app U s` of a
section `s` over an open `U` is `s ^ d`. -/
theorem normApp_pullback {X Y : Scheme.{u}} (f : X ⟶ Y)
    [DCAG.Morphisms.IsFiniteLocallyFree f] (d : ℕ)
    [DCAG.Morphisms.IsFiniteLocallyFreeOfRank f d] (U : Y.Opens) (s : Γ(Y, U)) :
    normApp f U (f.app U s) = s ^ d := by
  refine section_eq_of_affine_restrictions _ _ _ fun V i ↦ ?_
  rw [← normApp_naturality, normApp_affine f V, map_pow]
  have he := congr($(f.naturality i.op) s)
  simp only [ConcreteCategory.comp_apply] at he
  change f.app V.1 (Y.presheaf.map i.op s) =
    X.presheaf.map ((Opens.map f.base).map i).op (f.app U s) at he
  rw [← he, affineLocalNorm_pullback f d]

/-! ### Stacks Tag 0BD2 -/

/-- A norm map is the *determinant norm* if, on every affine open where the corresponding algebra
is finite free, its value is the determinant of multiplication. -/
def IsDeterminantNorm {X Y : Scheme.{u}} {f : X ⟶ Y} (N : MorphismNormMap f) : Prop :=
  ∀ (U : Y.Opens), IsAffineOpen U → IsAffineOpen (f ⁻¹ᵁ U) →
    letI := (f.app U).hom.toAlgebra
    ∀ (_ : Module.Free Γ(Y, U) Γ(X, f ⁻¹ᵁ U)) (_ : Module.Finite Γ(Y, U) Γ(X, f ⁻¹ᵁ U))
      (s : Γ(X, f ⁻¹ᵁ U)), N.app U s = Algebra.norm Γ(Y, U) s

end DCAG.Norm

end

/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/RelativeProjSituation/BaseChangeInG.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Topologies.ModuleTypesOnSite
public import Preliminaries.ModulesOnSites.Sheaf.GlobalPresentationOfPresentation
public import Preliminaries.ModulesOnSites.Sheaf.Abelian
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentClosure
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjSituation.BaseChangeGluing

/-!
# Functoriality of the base change of the rings of sections in the morphism of base schemes

Let `𝒜`, `𝒜'` and `𝒜''` be quasi-coherent graded algebras on `S`, `S'` and `S''`. The base change
`𝒜(W) ⟶ 𝒜'(W')` along `g : S' ⟶ S` is restriction for `g = 𝟙 S`, and the base change along `q ≫ g`
is the composite of those along `g` and `q`.

## Main definitions

* `gradedPullbackId`: the isomorphism `(𝟙 X)^* A ≅ A` as a homomorphism of sheaves of graded
  algebras.

## Main results

* `pullbackIdHom_pullbackSection`: the isomorphism `(𝟙 X)^* M ≅ M` carries the pullback of a section
  to a smaller open to its restriction.
* `exists_pullbackSection_id`: every section of `(𝟙 X)^* M` is the pullback of a section of `M`.
* `gradedBaseChange_id`: the base change of the graded rings of sections along the identity is
  restriction.
* `pieceSectionHom_comp`: if `Θₙ` corresponds to `q^*Φₙ` followed by `Ψₙ` under `q^* g^* 𝒜ₙ ≅ (q ≫
  g)^* 𝒜ₙ`, the base change of homogeneous sections of degree `n` along `q ≫ g` is the composite of
  those along `g` and `q`.
* `gradedBaseChange_comp`: if the base change of homogeneous sections along `q ≫ g` is the composite
  of those along `g` and `q`, so is the base change of the graded rings of sections.

## References

* [Stacks Project, Tag 01N2](https://stacks.math.columbia.edu/tag/01N2)
* [Stacks Project, Tag 01O3](https://stacks.math.columbia.edu/tag/01O3)
* [Stacks Project, Tag 01ZR](https://stacks.math.columbia.edu/tag/01ZR)
-/

@[expose] public noncomputable section

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Opposite DirectSum
open HomogeneousIdeal

universe u

namespace DCAG.AlgebraicGeometry.ModuleLimits

/-! ### Pullback along the identity -/

/-- The restriction of a section to the same open is the section itself. -/
private theorem val_map_self {X : Scheme.{u}} (M : X.Modules) (U : X.Opens) (h : U ≤ U)
    (x : M.val.obj (op U)) : M.val.map (homOfLE h).op x = x := by
  rw [show (homOfLE h).op = 𝟙 (op U) from Subsingleton.elim _ _,
    ← PresheafOfModules.presheaf_map_apply_coe, M.val.presheaf.map_id]
  rfl

/-- The isomorphism `(𝟙 X)^* M ≅ M` carries the pullback of a section to the section. -/
theorem pullbackIdHom_unit {X : Scheme.{u}} (M : X.Modules) (U : X.Opens)
    (a : M.val.obj (op U)) :
    ((Scheme.Modules.pullbackId X).hom.app M).val.app (op U)
        (((Scheme.Modules.pullbackPushforwardAdjunction (𝟙 X)).unit.app M).val.app (op U) a)
      = a := by
  have h := CategoryTheory.unit_conjugateEquiv Adjunction.id
    (Scheme.Modules.pullbackPushforwardAdjunction (𝟙 X))
    (Scheme.Modules.pullbackId X).hom M
  rw [Scheme.Modules.conjugateEquiv_pullbackId_hom] at h
  exact (congrArg (fun t ↦ t.val.app (op U) a) h).symm

/-- The isomorphism `(𝟙 X)^* M ≅ M` carries the pullback of a section to a smaller open to its
restriction. -/
theorem pullbackIdHom_pullbackSection {X : Scheme.{u}} (M : X.Modules) (U V : X.Opens)
    (h : V ≤ (𝟙 X) ⁻¹ᵁ U) (h' : V ≤ U) (a : M.val.obj (op U)) :
    ((Scheme.Modules.pullbackId X).hom.app M).val.app (op V)
        (Scheme.Modules.pullbackSection (𝟙 X) M U V h a)
      = M.val.map (homOfLE h').op a :=
  (PresheafOfModules.naturality_apply ((Scheme.Modules.pullbackId X).hom.app M).val
      (homOfLE h).op _).trans
    (congrArg (fun z ↦ M.val.map (homOfLE h').op z) (pullbackIdHom_unit M U a))

/-- The isomorphism `(𝟙 X)^* M ≅ M` carries the pullback of a section to the same open to the
section. -/
theorem pullbackIdHom_pullbackSection_self {X : Scheme.{u}} (M : X.Modules)
    (U : X.Opens) (a : M.val.obj (op U)) :
    ((Scheme.Modules.pullbackId X).hom.app M).val.app (op U)
        (Scheme.Modules.pullbackSection (𝟙 X) M U U le_rfl a) = a :=
  (pullbackIdHom_pullbackSection M U U le_rfl le_rfl a).trans (val_map_self M U le_rfl a)

/-- The inverse of `(𝟙 X)^* M ≅ M` carries a section to its pullback. -/
theorem pullbackId_inv_app {X : Scheme.{u}} (M : X.Modules) (U : X.Opens)
    (a : M.val.obj (op U)) :
    (inv ((Scheme.Modules.pullbackId X).hom.app M)).val.app (op U) a
      = Scheme.Modules.pullbackSection (𝟙 X) M U U le_rfl a :=
  (congrArg (fun z ↦ (inv ((Scheme.Modules.pullbackId X).hom.app M)).val.app (op U) z)
      (pullbackIdHom_pullbackSection_self M U a)).symm.trans
    (inv_val_app_apply ((Scheme.Modules.pullbackId X).hom.app M) U _)

/-- Every section of `(𝟙 X)^* M` is the pullback of a section of `M`. -/
theorem exists_pullbackSection_id {X : Scheme.{u}} (M : X.Modules) (U : X.Opens)
    (x : ((Scheme.Modules.pullback (𝟙 X)).obj M).val.obj (op U)) :
    ∃ a : M.val.obj (op U), Scheme.Modules.pullbackSection (𝟙 X) M U U le_rfl a = x := by
  exact ⟨_, (pullbackId_inv_app M U _).symm.trans
    (inv_val_app_apply ((Scheme.Modules.pullbackId X).hom.app M) U x)⟩

end DCAG.AlgebraicGeometry.ModuleLimits

namespace DCAG.Conormal

open DCAG.AlgebraicGeometry.ModuleLimits

/-- The isomorphism `(𝟙 X)^* A ≅ A` as a homomorphism of sheaves of graded algebras. -/
def gradedPullbackId {X : Scheme.{u}}
    (A : SheafOfModules.GradedAlgebra.{u, u} X.ringCatSheaf) :
    SheafOfModules.GradedAlgebra.UnitalHom (gradedPullback (𝟙 X) A) A where
  app n := (Scheme.Modules.pullbackId X).hom.app (A.piece n)
  map_mul i j U x y := by
    obtain ⟨U⟩ := U
    obtain ⟨a, rfl⟩ := exists_pullbackSection_id (A.piece i) U x
    obtain ⟨b, rfl⟩ := exists_pullbackSection_id (A.piece j) U y
    refine Eq.trans ((congrArg (fun z ↦
        ((Scheme.Modules.pullbackId X).hom.app (A.piece (i + j))).val.app (op U) z)
          (gradedPullback_mul_pullbackSection (𝟙 X) A i j U a b)).trans
      (pullbackIdHom_pullbackSection_self (A.piece (i + j)) U
        ((A.mul i j).app (op U) a b))) ?_
    exact ((congrArg (fun p ↦ (A.mul i j).app (op U) p
          (((Scheme.Modules.pullbackId X).hom.app (A.piece j)).val.app (op U)
            (Scheme.Modules.pullbackSection (𝟙 X) (A.piece j) U U le_rfl b)))
        (pullbackIdHom_pullbackSection_self (A.piece i) U a)).trans
      (congrArg (fun q ↦ (A.mul i j).app (op U) a q)
        (pullbackIdHom_pullbackSection_self (A.piece j) U b))).symm
  map_one U := by
    obtain ⟨U⟩ := U
    exact (congrArg (fun z ↦
        ((Scheme.Modules.pullbackId X).hom.app (A.piece 0)).val.app (op U) z)
      (gradedPullback_one_eval (𝟙 X) A U)).trans
        (pullbackIdHom_pullbackSection_self (A.piece 0) U _)

/-- In degree `n`, `gradedPullbackId A` is the isomorphism `(𝟙 X)^* Aₙ ≅ Aₙ`. -/
@[simp] theorem gradedPullbackId_app {X : Scheme.{u}}
    (A : SheafOfModules.GradedAlgebra.{u, u} X.ringCatSheaf) (n : ℤ) :
    (gradedPullbackId A).app n = (Scheme.Modules.pullbackId X).hom.app (A.piece n) := rfl

/-- The homomorphism `gradedPullbackId A` is an isomorphism in every degree. -/
instance isIso_gradedPullbackId_app {X : Scheme.{u}}
    (A : SheafOfModules.GradedAlgebra.{u, u} X.ringCatSheaf) (n : ℤ) :
    IsIso ((gradedPullbackId A).app n) :=
  inferInstanceAs (IsIso ((Scheme.Modules.pullbackId X).app (A.piece n)).hom)

end DCAG.Conormal

namespace DCAG.RelativeProj.Situation

open DCAG.AlgebraicGeometry.ModuleLimits

/-! ### The base change along the identity -/

variable {s : Situation.{u}}

/-- The base change of homogeneous sections along the identity is restriction. -/
theorem pieceSectionHom_id (n : ℕ) (W W' : s.base.Opens)
    (h : W' ≤ (𝟙 s.base) ⁻¹ᵁ W) (h' : W' ≤ W) (a : s.sectionPieces W n) :
    pieceSectionHom (𝟙 s.base) (DCAG.Conormal.gradedPullbackId s.algebra) n W W' h a
      = (s.algebra.piece (n : ℤ)).val.map (homOfLE h').op a :=
  (pieceSectionHom_apply (𝟙 s.base) (DCAG.Conormal.gradedPullbackId s.algebra) n W W' h
      a).trans
    (pullbackIdHom_pullbackSection (s.algebra.piece (n : ℤ)) W W' h h' a)

/-- The base change of the rings of sections along the identity is restriction. -/
theorem sectionRingBaseChange_id (W W' : s.base.Opens)
    (h : W' ≤ (𝟙 s.base) ⁻¹ᵁ W) (h' : W' ≤ W) (x : s.sectionRing W) :
    sectionRingBaseChange (𝟙 s.base) (DCAG.Conormal.gradedPullbackId s.algebra) W W' h x
      = sectionRingRestrict s W' W h' x := by
  induction x using DirectSum.induction_on with
  | zero => rw [map_zero, map_zero]
  | of n a =>
      exact (sectionRingBaseChange_of (𝟙 s.base) (DCAG.Conormal.gradedPullbackId s.algebra)
            W W' h n a).trans
        ((congrArg (DirectSum.of (s.sectionPieces W') n)
            (pieceSectionHom_id n W W' h h' a)).trans
          ((sectionRingStructure s).restrict_of W' W h' n a).symm)
  | add x y hx hy => rw [map_add, map_add, hx, hy]

/-- The base change of the graded rings of sections along the identity is restriction. -/
theorem gradedBaseChange_id (W W' : s.base.Opens) (h : W' ≤ (𝟙 s.base) ⁻¹ᵁ W)
    (h' : W' ≤ W) :
    gradedBaseChange (𝟙 s.base) (DCAG.Conormal.gradedPullbackId s.algebra) W W' h
      = s.gradedRestrict h' :=
  DFunLike.ext _ _ fun x ↦ sectionRingBaseChange_id W W' h h' x

/-! ### The base change along a composite -/

section Comp

variable {s' s'' : Situation.{u}} (g : s'.base ⟶ s.base) (q : s''.base ⟶ s'.base)
  (Φ : SheafOfModules.GradedAlgebra.UnitalHom
    (DCAG.Conormal.gradedPullback g s.algebra) s'.algebra)
  (Ψ : SheafOfModules.GradedAlgebra.UnitalHom
    (DCAG.Conormal.gradedPullback q s'.algebra) s''.algebra)
  (Θ : SheafOfModules.GradedAlgebra.UnitalHom
    (DCAG.Conormal.gradedPullback (q ≫ g) s.algebra) s''.algebra)

/-- If `Θₙ` corresponds to `q^*Φₙ` followed by `Ψₙ` under `q^* g^* 𝒜ₙ ≅ (q ≫ g)^* 𝒜ₙ`, the base
change of homogeneous sections of degree `n` along `q ≫ g` is the composite of those along `g` and
`q`. -/
theorem pieceSectionHom_comp (n : ℕ)
    (hΘ : canHom q g (q ≫ g) rfl (s.algebra.piece (n : ℤ)) ≫ Θ.app (n : ℤ) =
      (Scheme.Modules.pullback q).map (Φ.app (n : ℤ)) ≫ Ψ.app (n : ℤ))
    (W : s.base.Opens) (W' : s'.base.Opens) (W'' : s''.base.Opens)
    (h : W' ≤ g ⁻¹ᵁ W) (h' : W'' ≤ q ⁻¹ᵁ W') (h'' : W'' ≤ (q ≫ g) ⁻¹ᵁ W)
    (a : s.sectionPieces W n) :
    pieceSectionHom q Ψ n W' W'' h' (pieceSectionHom g Φ n W W' h a)
      = pieceSectionHom (q ≫ g) Θ n W W'' h'' a := by
  set d : ((Scheme.Modules.pullback q).obj
      ((Scheme.Modules.pullback g).obj (s.algebra.piece (n : ℤ)))).val.obj (op W'') :=
    Scheme.Modules.pullbackSection q
      ((Scheme.Modules.pullback g).obj (s.algebra.piece (n : ℤ))) W' W'' h'
      (Scheme.Modules.pullbackSection g (s.algebra.piece (n : ℤ)) W W' h a) with hd
  have hleft : pieceSectionHom q Ψ n W' W'' h' (pieceSectionHom g Φ n W W' h a)
      = ((Scheme.Modules.pullback q).map (Φ.app (n : ℤ)) ≫ Ψ.app (n : ℤ)).val.app (op W'') d :=
    (pieceSectionHom_apply q Ψ n W' W'' h' _).trans
      (congrArg (fun z ↦ (Ψ.app (n : ℤ)).val.app (op W'') z)
        (Scheme.Modules.pullbackSection_naturality q (Φ.app (n : ℤ)) W' W'' h'
          (Scheme.Modules.pullbackSection g (s.algebra.piece (n : ℤ)) W W' h a)).symm)
  have hright : pieceSectionHom (q ≫ g) Θ n W W'' h'' a
      = (canHom q g (q ≫ g) rfl (s.algebra.piece (n : ℤ)) ≫ Θ.app (n : ℤ)).val.app (op W'') d :=
    (pieceSectionHom_apply (q ≫ g) Θ n W W'' h'' a).trans
      (congrArg (fun z ↦ (Θ.app (n : ℤ)).val.app (op W'') z)
        (canHom_val_app_pullbackSection q g (q ≫ g) rfl (s.algebra.piece (n : ℤ)) W W' W''
          h h' h'' a).symm)
  exact hleft.trans ((congrArg (fun k : (DCAG.Conormal.gradedPullback q
      (DCAG.Conormal.gradedPullback g s.algebra)).piece (n : ℤ) ⟶
        s''.algebra.piece (n : ℤ) ↦ k.val.app (op W'') d) hΘ).symm.trans hright.symm)

/-- If the base change of homogeneous sections along `q ≫ g` is the composite of those along `g` and
`q`, so is the base change of the rings of sections. -/
theorem sectionRingBaseChange_comp (W : s.base.Opens) (W' : s'.base.Opens)
    (W'' : s''.base.Opens) (h : W' ≤ g ⁻¹ᵁ W) (h' : W'' ≤ q ⁻¹ᵁ W')
    (h'' : W'' ≤ (q ≫ g) ⁻¹ᵁ W)
    (hΘ : ∀ (n : ℕ) (a : s.sectionPieces W n),
      pieceSectionHom q Ψ n W' W'' h' (pieceSectionHom g Φ n W W' h a)
        = pieceSectionHom (q ≫ g) Θ n W W'' h'' a)
    (x : s.sectionRing W) :
    sectionRingBaseChange q Ψ W' W'' h' (sectionRingBaseChange g Φ W W' h x)
      = sectionRingBaseChange (q ≫ g) Θ W W'' h'' x := by
  induction x using DirectSum.induction_on with
  | zero => rw [map_zero, map_zero, map_zero]
  | of n a =>
      exact (congrArg (fun z : s'.sectionRing W' ↦ sectionRingBaseChange q Ψ W' W'' h' z)
          (sectionRingBaseChange_of g Φ W W' h n a)).trans
        ((sectionRingBaseChange_of q Ψ W' W'' h' n _).trans
          ((congrArg (DirectSum.of (s''.sectionPieces W'') n) (hΘ n a)).trans
            (sectionRingBaseChange_of (q ≫ g) Θ W W'' h'' n a).symm))
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]

/-- If the base change of homogeneous sections along `q ≫ g` is the composite of those along `g` and
`q`, so is the base change of the graded rings of sections. -/
theorem gradedBaseChange_comp (W : s.base.Opens) (W' : s'.base.Opens)
    (W'' : s''.base.Opens) (h : W' ≤ g ⁻¹ᵁ W) (h' : W'' ≤ q ⁻¹ᵁ W')
    (h'' : W'' ≤ (q ≫ g) ⁻¹ᵁ W)
    (hΘ : ∀ (n : ℕ) (a : s.sectionPieces W n),
      pieceSectionHom q Ψ n W' W'' h' (pieceSectionHom g Φ n W W' h a)
        = pieceSectionHom (q ≫ g) Θ n W W'' h'' a) :
    (gradedBaseChange q Ψ W' W'' h').comp (gradedBaseChange g Φ W W' h)
      = gradedBaseChange (q ≫ g) Θ W W'' h'' :=
  DFunLike.ext _ _ fun x ↦
    sectionRingBaseChange_comp g q Φ Ψ Θ W W' W'' h h' h'' hΘ x

end Comp

/-! ### The relative `Proj` -/

/-- For `g = 𝟙 S`, the morphism `Proj 𝒜(W') ⟶ Proj 𝒜(W) ⟶ Proj_S(𝒜)` is the canonical open
immersion. -/
theorem chartBaseChangeHom_id (W W' : s.base.affineOpens)
    (h : W'.1 ≤ (𝟙 s.base) ⁻¹ᵁ W.1) :
    chartBaseChangeHom (𝟙 s.base) (DCAG.Conormal.gradedPullbackId s.algebra)
        (fun m ↦ DCAG.Conormal.isIso_gradedPullbackId_app s.algebra (m : ℤ)) W W' h
      = relativeProjChart s W' := by
  have h' : W' ≤ W := h
  have hirr : (s.chartGrading W')₊ ≤ ((s.chartGrading W)₊).map (s.gradedRestrict h') :=
    s.chartsCartesian.irrelevant_le h'
  rw [chartBaseChangeHom, Proj.map_congr (gradedBaseChange_id W.1 W'.1 h h') _ hirr,
    show AlgebraicGeometry.Proj.map (s.gradedRestrict h') hirr =
      projInclusionMap s W'.1 W.1 h' W'.2 W.2 from rfl,
    relativeProjChart_transition s h']

/-- For `g = 𝟙 S`, the morphism `Proj_S(𝒜) ⟶ Proj_S(𝒜)` is the identity. -/
theorem relativeProjBaseChange_id :
    relativeProjBaseChange (𝟙 s.base) (DCAG.Conormal.gradedPullbackId s.algebra)
        (fun m ↦ DCAG.Conormal.isIso_gradedPullbackId_app s.algebra (m : ℤ))
      = 𝟙 (relativeProj s) := by
  refine (baseChangeCover (𝟙 s.base)).hom_ext _ _ fun p ↦ ?_
  refine (relativeProjChart_comp_relativeProjBaseChange (𝟙 s.base)
    (DCAG.Conormal.gradedPullbackId s.algebra)
    (fun m ↦ DCAG.Conormal.isIso_gradedPullbackId_app s.algebra (m : ℤ)) p).trans ?_
  exact (chartBaseChangeHom_id p.1.2 p.1.1 p.2).trans (Category.comp_id _).symm

end DCAG.RelativeProj.Situation

end

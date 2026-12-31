/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Flatness/Flattening/BlowupIntegralFibresSituation.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import SchemeTheory.Divisors.StrictTransformAdmissibleOpen
public import SchemeTheory.Divisors.StrictTransformOffExceptional
public import SchemeTheory.MoreOnFlatness.Blowup.StrictTransformProblem.FreeOnSurjectiveOpen
public import SchemeTheory.MoreOnFlatness.Blowup.StrictTransformProblem.LocalGlobal
public import SchemeTheory.PropertiesOfSchemes.ExtendFiniteType.IdealSheafOfHomComap

/-!
# Flattening for families with geometrically integral fibres: the situation

## Main definitions

* `AlgebraicGeometry.FlatteningSituation`: a flat affine morphism `f : X ⟶ S` of finite presentation
  with geometrically integral fibres to a quasi-compact and quasi-separated scheme, a quasi-compact
  open `U` of `S`, and a quasi-coherent module `F` of finite type on `X` that is of finite
  presentation over `U` and finite locally free near the generic points of the fibres over `U`.
* `AlgebraicGeometry.FlatteningSituation.problem`: the problem to find a `U`-admissible blowup of
  `S` for which the strict transform of `F` is finite locally free on an open that surjects onto the
  blowup.
* `AlgebraicGeometry.FlatteningSituation.restrict`,
  `AlgebraicGeometry.FlatteningSituation.transform`: the situation over a quasi-compact open of `S`
  and over a `U`-admissible blowup.

## References

* [Stacks Project, Tag 080F](https://stacks.math.columbia.edu/tag/080F)
* [Stacks Project, Tag 080Y](https://stacks.math.columbia.edu/tag/080Y)
* [Stacks Project, Tag 0811](https://stacks.math.columbia.edu/tag/0811)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

namespace AlgebraicGeometry

/-! ### Points of a fibre product -/

/-- The two projections of a point of a fibre product have the same image in the base. -/
private theorem apply_fst_eq_apply_snd {X S T : Scheme.{u}} (f : X ⟶ S) (b : T ⟶ S)
    (z : ↥(Limits.pullback f b)) :
    f (pullback.fst f b z) = b (pullback.snd f b z) := by
  rw [← Scheme.Hom.comp_apply, pullback.condition, Scheme.Hom.comp_apply]

/-- Let `z` be a point of `X ×_S T` with closure containing its fibre over `T`.  The closure of the
image of `z` in `X` contains the fibre of this image over `S`. -/
private theorem fibre_subset_closure_of_pullback {X S T : Scheme.{u}} (f : X ⟶ S) (b : T ⟶ S)
    (z : ↥(Limits.pullback f b))
    (hz : (pullback.snd f b).base ⁻¹' {(pullback.snd f b).base z} ⊆ closure {z}) :
    f.base ⁻¹' {f.base ((pullback.fst f b).base z)} ⊆
      closure {(pullback.fst f b).base z} := by
  intro x hx
  obtain ⟨w, rfl, hw⟩ := Scheme.Pullback.exists_preimage_pullback x (pullback.snd f b z)
    (Eq.trans hx (apply_fst_eq_apply_snd f b z))
  exact specializes_iff_mem_closure.mp
    ((specializes_iff_mem_closure.mpr (hz hw)).map (pullback.fst f b).continuous)

/-- Let `T` be an open subscheme of `S` and `z` a point of `X ×_S T`.  If the closure of the image
of `z` in `X` contains its fibre over `S`, then the closure of `z` contains its fibre over `T`. -/
theorem fibre_subset_closure_pullback_of_isOpenImmersion {X S T : Scheme.{u}} (f : X ⟶ S)
    (b : T ⟶ S) [IsOpenImmersion b] (z : ↑(Limits.pullback f b))
    (hz : f.base ⁻¹' {f.base ((pullback.fst f b).base z)} ⊆
      closure {(pullback.fst f b).base z}) :
    (pullback.snd f b).base ⁻¹' {(pullback.snd f b).base z} ⊆ closure {z} := by
  intro w hw
  have h : f (pullback.fst f b w) = f (pullback.fst f b z) := by
    rw [apply_fst_eq_apply_snd, apply_fst_eq_apply_snd]
    exact congrArg b hw
  exact specializes_iff_mem_closure.mp
    ((pullback.fst f b).isOpenEmbedding.isEmbedding.isInducing.specializes_iff.mp
      (specializes_iff_mem_closure.mpr (hz h)))

/-- Let `q : Y ⟶ X` map the open `B` of `Y` to the open `A` of `X`.  If `F` is of finite
presentation over `A`, then its inverse image is of finite presentation over `B`. -/
private theorem isFinitePresentation_restrict_of_le {X Y : Scheme.{u}} (q : Y ⟶ X) (F : X.Modules)
    (A : X.Opens) (hA : (F.restrict A.ι).IsFinitePresentation) (B : Y.Opens)
    (hB : B ≤ q ⁻¹ᵁ A) :
    (((Scheme.Modules.pullback q).obj F).restrict B.ι).IsFinitePresentation := by
  let m : B.toScheme ⟶ A.toScheme := IsOpenImmersion.lift A.ι (B.ι ≫ q) (by
    rintro _ ⟨v, rfl⟩
    rw [Scheme.Opens.range_ι]
    exact hB v.2)
  have hm : m ≫ A.ι = B.ι ≫ q := IsOpenImmersion.lift_fac _ _ _
  refine (SheafOfModules.isFinitePresentation.{u, u, u} _).prop_of_iso ?_
    (DCAG.AlgebraicGeometry.ModuleLimits.isFinitePresentation_pullback m (F.restrict A.ι))
  exact (Scheme.Modules.pullback m).mapIso
      ((Scheme.Modules.restrictFunctorIsoPullback A.ι).app F) ≪≫
    (Scheme.Modules.pullbackComp m A.ι).app F ≪≫ (Scheme.Modules.pullbackCongr hm).app F ≪≫
      ((Scheme.Modules.pullbackComp B.ι q).app F).symm ≪≫
        ((Scheme.Modules.restrictFunctorIsoPullback B.ι).app
          ((Scheme.Modules.pullback q).obj F)).symm

/-! ### The situation -/

/-- A flat affine morphism `X ⟶ S` of finite presentation with geometrically integral fibres to a
quasi-compact and quasi-separated scheme, a quasi-compact open `U` of `S`, and a quasi-coherent
module of finite type on `X` that is of finite presentation over `U` and finite locally free near
every point over `U` whose closure contains its fibre. -/
structure FlatteningSituation where
  /-- The base scheme. -/
  S : Scheme.{u}
  [compactSpace : CompactSpace S]
  [quasiSeparatedSpace : QuasiSeparatedSpace S]
  /-- The scheme over the base. -/
  X : Scheme.{u}
  /-- The structure morphism. -/
  f : X ⟶ S
  [isAffineHom : IsAffineHom f]
  [flat : Flat f]
  [geometricallyIntegral : GeometricallyIntegral f]
  /-- The structure morphism is of finite presentation. -/
  finitePresentation : AlgebraicGeometry.FinitePresentation f
  /-- The module. -/
  F : X.Modules
  [quasicoherent : F.IsQuasicoherent]
  [finiteType : F.IsFiniteType]
  /-- The open of the base. -/
  U : S.Opens
  /-- The open is quasi-compact. -/
  compact_U : IsCompact (U : Set S)
  /-- The module is of finite presentation over the open. -/
  finitePresentation_restrict : (F.restrict (f ⁻¹ᵁ U).ι).IsFinitePresentation
  /-- The module is finite locally free near every point over the open whose closure contains its
  fibre. -/
  free_at_generic : ∀ x : X, f.base x ∈ U → f.base ⁻¹' {f.base x} ⊆ closure {x} →
    ∃ r : ℕ, FreeAtPointOfRank F x r

attribute [instance] FlatteningSituation.compactSpace FlatteningSituation.quasiSeparatedSpace
  FlatteningSituation.isAffineHom FlatteningSituation.flat
  FlatteningSituation.geometricallyIntegral FlatteningSituation.quasicoherent
  FlatteningSituation.finiteType

namespace FlatteningSituation

variable (D : FlatteningSituation.{u})

/-- The strict-transform problem for the property that the strict transform is finite locally free
on an open that surjects onto the base. -/
def problem : StrictTransformProblem.{u} where
  S := D.S
  X := D.X
  f := D.f
  F := D.F
  U := D.U
  compact_U := D.compact_U
  P := fun g G ↦ FreeOnSurjectiveOpen g G
  invariant_under_iso := freeOnSurjectiveOpen_iff_of_iso
  stable := by
    intro Y T _ _ g G _ p _ I _ _ hP
    exact freeOnSurjectiveOpen_strictTransform g G I hP

/-- Some `U`-admissible blowup of `S` makes the strict transform of `F` finite locally free on an
open that surjects onto the blowup. -/
def IsSolvable : Prop := D.problem.IsSolvable

/-! ### Restriction to an open of the base -/

/-- Let `z` be a point of the base change to an open of `S` that lies over `U` and whose closure
contains its fibre.  Its image in `X` has the same properties. -/
theorem mem_and_fibre_subset_closure_pullback (W : D.S.Opens)
    (z : ↑(Limits.pullback D.f W.ι))
    (hz : (pullback.snd D.f W.ι).base z ∈ (W.ι ⁻¹ᵁ D.U : W.toScheme.Opens))
    (hgen : (pullback.snd D.f W.ι).base ⁻¹' {(pullback.snd D.f W.ι).base z} ⊆ closure {z}) :
    D.f.base ((pullback.fst D.f W.ι).base z) ∈ D.U ∧
      D.f.base ⁻¹' {D.f.base ((pullback.fst D.f W.ι).base z)} ⊆
        closure {(pullback.fst D.f W.ι).base z} ∧
      D.f.base ((pullback.fst D.f W.ι).base z) =
        W.ι.base ((pullback.snd D.f W.ι).base z) := by
  have h := apply_fst_eq_apply_snd D.f W.ι z
  exact ⟨by rw [h]; exact hz, fibre_subset_closure_of_pullback D.f W.ι z hgen, h⟩

/-- The situation over a quasi-compact open of `S`. -/
def restrict (W : D.S.Opens) (hW : IsCompact (W : Set D.S)) : FlatteningSituation.{u} where
  S := W.toScheme
  compactSpace := isCompact_iff_compactSpace.mp hW
  quasiSeparatedSpace := W.ι.isOpenEmbedding.quasiSeparatedSpace
  X := Limits.pullback D.f W.ι
  f := pullback.snd D.f W.ι
  isAffineHom := MorphismProperty.IsStableUnderBaseChange.of_isPullback
    (.of_hasPullback D.f W.ι) D.isAffineHom
  geometricallyIntegral := MorphismProperty.IsStableUnderBaseChange.of_isPullback
    (.of_hasPullback D.f W.ι) D.geometricallyIntegral
  finitePresentation := .of_isPullback (.of_hasPullback D.f W.ι) D.finitePresentation
  F := (Scheme.Modules.pullback (pullback.fst D.f W.ι)).obj D.F
  finiteType := SheafOfModules.pullback_isFiniteType
    (pullback.fst D.f W.ι).toLRSHom.toShHom D.F
  U := W.ι ⁻¹ᵁ D.U
  compact_U := (D.problem.restrict W hW).compact_U
  finitePresentation_restrict := by
    refine isFinitePresentation_restrict_of_le (pullback.fst D.f W.ι) D.F
      (D.f ⁻¹ᵁ D.U) D.finitePresentation_restrict _ fun z hz ↦ ?_
    change D.f (pullback.fst D.f W.ι z) ∈ D.U
    rw [apply_fst_eq_apply_snd]
    exact hz
  free_at_generic z hz hgen := by
    obtain ⟨h₁, h₂, -⟩ := D.mem_and_fibre_subset_closure_pullback W z hz hgen
    obtain ⟨r, hr⟩ := D.free_at_generic _ h₁ h₂
    exact ⟨r, freeAtPointOfRank_pullback (pullback.fst D.f W.ι) D.F z r hr⟩

/-- The restricted situation has the restricted problem. -/
theorem isSolvable_restrict (W : D.S.Opens) (hW : IsCompact (W : Set D.S))
    (h : (D.restrict W hW).IsSolvable) : (D.problem.restrict W hW).IsSolvable := h

/-- If `F` is finite locally free of rank `r` near every point over `U` whose closure contains its
fibre, then the same holds after restriction to an open of `S`. -/
theorem freeAtPointOfRank_restrict (W : D.S.Opens) (hW : IsCompact (W : Set D.S)) (r : ℕ)
    (hr : ∀ x : D.X, D.f.base x ∈ D.U → D.f.base ⁻¹' {D.f.base x} ⊆ closure {x} →
      FreeAtPointOfRank D.F x r) :
    ∀ z : (D.restrict W hW).X, (D.restrict W hW).f.base z ∈ (D.restrict W hW).U →
      (D.restrict W hW).f.base ⁻¹' {(D.restrict W hW).f.base z} ⊆ closure {z} →
        FreeAtPointOfRank (D.restrict W hW).F z r := by
  intro z hz hgen
  obtain ⟨h1, h2, -⟩ := D.mem_and_fibre_subset_closure_pullback W z hz hgen
  exact freeAtPointOfRank_pullback (pullback.fst D.f W.ι) D.F z r (hr _ h1 h2)

/-! ### The strict transform along an admissible blowup -/

variable (C : D.S.IdealSheafData)

/-- A property stable under base change passes from a flat morphism to its strict transforms. -/
private theorem strictTransformToBlowUp_of_flat (P : MorphismProperty Scheme.{u})
    [P.IsStableUnderBaseChange] {X S : Scheme.{u}} (f : X ⟶ S) [Flat f] (hf : P f)
    (I : S.IdealSheafData) : P (strictTransformToBlowUp f I) := by
  have := isIso_strictTransform_subschemeι f I
  have := MorphismProperty.IsStableUnderBaseChange.respectsIso (P := P)
  exact (P.cancel_left_of_respectsIso _ _).mpr (P.pullback_snd f (blowUpToBase I) hf)

/-- Let `z` be a point of the strict transform of `X` over the inverse image of `U` whose closure
contains its fibre.  Then the image of `z` in `X` lies over `U`, its closure contains its fibre, and
if `F` is finite locally free of rank `r` near this image, then so is the strict transform of `F`
near `z`. -/
theorem exists_point_of_strictTransform (C : D.S.IdealSheafData)
    (z' : ↑(DCAG.StrictTransform.scheme D.f (blowUpToBase C) (exceptionalIdeal C)))
    (hz' : (strictTransformToBlowUp D.f C).base z' ∈
      (blowUpToBase C ⁻¹ᵁ D.U : (blowUp C).Opens))
    (hgen : (strictTransformToBlowUp D.f C).base ⁻¹'
      {(strictTransformToBlowUp D.f C).base z'} ⊆ closure {z'}) :
    ∃ x : D.X, D.f.base x ∈ D.U ∧ D.f.base ⁻¹' {D.f.base x} ⊆ closure {x} ∧
      D.f.base x = (blowUpToBase C).base ((strictTransformToBlowUp D.f C).base z') ∧
      ∀ r : ℕ, FreeAtPointOfRank D.F x r →
        FreeAtPointOfRank (strictTransformBlowUpModule D.f C D.F) z' r := by
  have := isIso_strictTransform_subschemeι D.f C
  let s := (DCAG.StrictTransform.ideal D.f (blowUpToBase C) (exceptionalIdeal C)).subschemeι
  have hz := apply_fst_eq_apply_snd D.f (blowUpToBase C) (s z')
  refine ⟨pullback.fst D.f (blowUpToBase C) (s z'), ?_,
    fibre_subset_closure_of_pullback D.f (blowUpToBase C) (s z') fun w hw ↦ ?_, hz, fun r hr ↦
      freeAtPointOfRank_pullback s
        (DCAG.StrictTransform.sheaf D.f (blowUpToBase C) (exceptionalIdeal C) D.F) z' r
        (freeAtPointOfRank_strictTransformSheaf D.f C D.F (s z') r hr)⟩
  · rw [hz]
    exact hz'
  · obtain ⟨w, rfl⟩ := s.surjective w
    exact specializes_iff_mem_closure.mp
      ((specializes_iff_mem_closure.mpr (hgen (a := w) hw)).map s.continuous)

/-- Over the inverse image of `U` the strict transform of `F` on the base change of `X` is of finite
presentation. -/
private theorem isFinitePresentation_strictTransformSheaf_restrict
    (hCU : Disjoint (D.U : Set D.S) (C.support : Set D.S)) :
    ((DCAG.StrictTransform.sheaf D.f (blowUpToBase C) (exceptionalIdeal C) D.F).restrict
      (pullback.snd D.f (blowUpToBase C) ⁻¹ᵁ (blowUpToBase C ⁻¹ᵁ D.U)).ι).IsFinitePresentation := by
  have h := isFinitePresentation_strictTransformSheaf_on_admissible_open D.f C D.F D.U hCU
    ((SheafOfModules.isFinitePresentation.{u, u, u} _).prop_of_iso
      ((Scheme.Modules.restrictFunctorIsoPullback _).app D.F) D.finitePresentation_restrict)
  exact (SheafOfModules.isFinitePresentation.{u, u, u} _).prop_of_iso
    ((Scheme.Modules.restrictFunctorIsoPullback _).app _).symm h

/-- The situation given by the strict transforms over a `U`-admissible blowup of `S`. -/
def transform (hC : FinitePresentation C.subschemeι)
    (hCU : Disjoint (D.U : Set D.S) (C.support : Set D.S)) : FlatteningSituation.{u} where
  S := blowUp C
  compactSpace := (D.problem.transform C hC).compactSpace
  quasiSeparatedSpace := (D.problem.transform C hC).quasiSeparatedSpace
  X := DCAG.StrictTransform.scheme D.f (blowUpToBase C) (exceptionalIdeal C)
  f := strictTransformToBlowUp D.f C
  isAffineHom := by exact strictTransformToBlowUp_of_flat @IsAffineHom D.f D.isAffineHom C
  flat := by exact strictTransformToBlowUp_of_flat @Flat D.f D.flat C
  geometricallyIntegral := by
    exact strictTransformToBlowUp_of_flat @GeometricallyIntegral D.f D.geometricallyIntegral C
  finitePresentation := by
    exact ⟨strictTransformToBlowUp_of_flat @LocallyOfFinitePresentation D.f
        D.finitePresentation.1 C,
      strictTransformToBlowUp_of_flat @QuasiCompact D.f D.finitePresentation.2.1 C,
      strictTransformToBlowUp_of_flat @QuasiSeparated D.f D.finitePresentation.2.2 C⟩
  F := strictTransformBlowUpModule D.f C D.F
  finiteType :=
    have := isFiniteType_strictTransformSheaf D.f C D.F
    SheafOfModules.pullback_isFiniteType _ _
  U := blowUpToBase C ⁻¹ᵁ D.U
  compact_U := (D.problem.transform C hC).compact_U
  finitePresentation_restrict := by
    exact isFinitePresentation_restrict_of_le _ _ _
      (D.isFinitePresentation_strictTransformSheaf_restrict C hCU) _ fun _ hw ↦ hw
  free_at_generic z hz hgen := by
    obtain ⟨x, h₁, h₂, -, h₃⟩ := D.exists_point_of_strictTransform C z hz hgen
    obtain ⟨r, hr⟩ := D.free_at_generic x h₁ h₂
    exact ⟨r, h₃ r hr⟩

/-- The transformed situation has the transformed problem. -/
theorem isSolvable_transform (hC : FinitePresentation C.subschemeι)
    (hCU : Disjoint (D.U : Set D.S) (C.support : Set D.S))
    (h : (D.transform C hC hCU).IsSolvable) : (D.problem.transform C hC).IsSolvable := h

/-- If `F` is finite locally free of rank `r` near every point over `U` whose closure contains its
fibre, then so is its strict transform over a `U`-admissible blowup. -/
theorem freeAtPointOfRank_transform (hC : FinitePresentation C.subschemeι)
    (hCU : Disjoint (D.U : Set D.S) (C.support : Set D.S)) (r : ℕ)
    (hr : ∀ x : D.X, D.f.base x ∈ D.U → D.f.base ⁻¹' {D.f.base x} ⊆ closure {x} →
      FreeAtPointOfRank D.F x r) :
    ∀ z : (D.transform C hC hCU).X,
      (D.transform C hC hCU).f.base z ∈ (D.transform C hC hCU).U →
        (D.transform C hC hCU).f.base ⁻¹' {(D.transform C hC hCU).f.base z} ⊆ closure {z} →
          FreeAtPointOfRank (D.transform C hC hCU).F z r := by
  intro z hz hgen
  obtain ⟨x, h1, h2, -, h3⟩ := D.exists_point_of_strictTransform C z hz hgen
  exact h3 r (hr x h1 h2)

end FlatteningSituation

end AlgebraicGeometry

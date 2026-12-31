/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/BirationalIsoOverDenseOpen.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.BirationalDenseOpenIso
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.BirationalGenericStalk
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.BirationalNormalization
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.FiniteOverDenseOpenSubspace

/-!
# A birational morphism is an isomorphism over a dense open subspace

Let `f : X ⟶ Y` be a birational morphism of decent algebraic spaces with finitely many irreducible
components.  Let `f` be quasi-compact or separated, and let `f` be locally of finite type with `Y`
reduced, or locally of finite presentation.  Then `f` is an isomorphism over a dense open subspace
of `Y`.

## Main results

* `AlgebraicGeometry.Space.isIso_of_isOpenImmersion_section_of_dense`: a separated morphism with a
  section that is an open immersion with dense image is an isomorphism.
* `AlgebraicGeometry.Space.exists_isDenseOpenSubspace_isIso_pullback_snd_of_isBirational`: the
  statement above (Stacks 0BBF).

## Implementation notes

The points of codimension zero of `X` are those over the points of codimension zero of `Y`.  So `f`
is finite over a dense open `V₀ ⊆ Y` (Stacks 0BBC).  By
`AlgebraicGeometry.Space.exists_dense_isOpenSubspace_isIso_of_isBirational` (Stacks 0BBE) it
restricts to an isomorphism `U ⟶ V` of dense opens. Over `W = V₀ ∩ V` the inverse of this
isomorphism gives a section that is an open immersion with dense image. The image is closed, since
`f` is separated over `W`.

## References

* [Stacks Project, Tag 0BBF](https://stacks.math.columbia.edu/tag/0BBF)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

namespace AlgebraicGeometry.Space

attribute [local instance] pointTopology

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-! ### The points of codimension zero -/

/-- The points of codimension zero of the source of a birational morphism are the points over the
points of codimension zero of the target. -/
private theorem preimage_codimensionZeroPoints_of_isBirational
    {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hX : IsAlgebraicSpace B S hS X) (hY : IsAlgebraicSpace B S hS Y)
    (hdecentX : IsDecentSpace B S hS X) (hdecentY : IsDecentSpace B S hS Y)
    (hfiniteX : (letI := pointTopology B S hS X
      (irreducibleComponents (points B S hS X)).Finite))
    (hfiniteY : (letI := pointTopology B S hS Y
      (irreducibleComponents (points B S hS Y)).Finite))
    (f : X ⟶ Y)
    (hf : IsBirational B S hS hX hY hdecentX hdecentY hfiniteX hfiniteY f) :
    (pointsMap B S hS X f) ⁻¹' {y : points B S hS Y | localRingDimension B S hS y = 0} =
      {x : points B S hS X | localRingDimension B S hS x = 0} := by
  refine Set.Subset.antisymm (fun x hx ↦ ?_) fun x hx ↦
    localRingDimension_eq_zero_of_isBirational B S hS hX hY hfiniteX hfiniteY hdecentX hdecentY hf
      x hx
  obtain ⟨η, hη, hηx⟩ := (hf.bijOn B S hS hX hY hdecentX hdecentY hfiniteX hfiniteY).surjOn
    ((mem_genericPoints_iff_localRingDimension_eq_zero B S hS hY hdecentY _).2 hx)
  obtain rfl := hf.eq_of_pointsMap_eq B S hS hX hY hdecentX hdecentY hfiniteX hfiniteY hη hηx.symm
  exact (mem_genericPoints_iff_localRingDimension_eq_zero B S hS hX hdecentX _).1 hη

/-! ### Morphisms that are isomorphisms on dense open subspaces -/

/-- A separated morphism of algebraic spaces with a section that is an open immersion with dense
image is an isomorphism. -/
theorem isIso_of_isOpenImmersion_section_of_dense
    {P W : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hP : IsAlgebraicSpace B S hS P) (hW : IsAlgebraicSpace B S hS W)
    (p : P ⟶ W) (t : W ⟶ P) (ht : t ≫ p = 𝟙 _)
    (htopen : IsOpenImmersion B S hS t)
    (hdense : Dense (Set.range (pointsMap B S hS W t)))
    (hsep : IsSeparated B S hS p) : IsIso p := by
  have htclosed : _root_.IsClosed (Set.range (pointsMap B S hS W t)) :=
    isClosed_range_of_comp_of_isSeparated B S hS hW hP hW _ p
      (ht ▸ universallyClosed_of_isIso B S hS _) hsep
  have hsurj : Function.Surjective (pointsMap B S hS W t) := by
    apply Set.range_eq_univ.mp
    simpa only [htclosed.closure_eq] using hdense.closure_eq
  have : IsIso t :=
    isIso_of_presheaf_isOpenImmersion_of_presheafSurjective B S hS _ htopen
      (presheafSurjective_of_isSurjective B S hS _ htopen.rep hsurj)
  have : IsIso (t ≫ p) := by
    rw [ht]
    infer_instance
  exact IsIso.of_isIso_comp_left t p

/-- Let `f : X ⟶ Y` restrict to an isomorphism `ψ : U ⟶ V` of open subspaces, and let `W ⊆ V`.  Then
`X ×_Y W ⟶ W` has a section `t`, and `t` is the base change of `U ⟶ X`. -/
private theorem exists_section_of_isIso_restriction {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (f : X ⟶ Y) {U : Subfunctor X} {V W : Subfunctor Y}
    (ψ : U.toFunctor ⟶ V.toFunctor) [IsIso ψ] (hψ : ψ ≫ V.ι = U.ι ≫ f) (hWV : W ≤ V) :
    ∃ t : W.toFunctor ⟶ pullback f W.ι, t ≫ pullback.snd f W.ι = 𝟙 _ ∧
      IsPullback (Subfunctor.homOfLe hWV ≫ inv ψ) t U.ι (pullback.fst f W.ι) := by
  have hcond : (Subfunctor.homOfLe hWV ≫ inv ψ ≫ U.ι) ≫ f = 𝟙 W.toFunctor ≫ W.ι := by
    rw [Category.assoc, Category.assoc, ← hψ, IsIso.inv_hom_id_assoc, Subfunctor.homOfLe_ι,
      Category.id_comp]
  have : Mono (U.ι ≫ f) := hψ ▸ mono_comp' (IsIso.mono_of_iso ψ) inferInstance
  have outer : IsPullback (Subfunctor.homOfLe hWV ≫ inv ψ) (𝟙 W.toFunctor) (U.ι ≫ f) W.ι :=
    IsPullback.of_vert_isIso_mono ⟨by simpa only [Category.assoc] using hcond⟩
  refine ⟨pullback.lift _ _ hcond, pullback.lift_snd _ _ _,
    .of_bot (v₂₁ := pullback.snd f W.ι) (v₂₂ := f) (h₃₁ := W.ι) ?_ ?_ (.of_hasPullback f W.ι)⟩
  · rwa [pullback.lift_snd]
  · rw [pullback.lift_fst, Category.assoc]

/-- Let `f : X ⟶ Y` restrict to an isomorphism `U ⟶ V` of open subspaces with `U` dense in
`X`.  Then `f` is an isomorphism over each open `W ⊆ V` over which it is finite. -/
private theorem isIso_pullback_snd_of_isIso_restriction
    {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hX : IsAlgebraicSpace B S hS X) (hY : IsAlgebraicSpace B S hS Y)
    (f : X ⟶ Y) {U : Subfunctor X} {V W : Subfunctor Y}
    (hU : IsOpenSubspace B S hS U) (hW : IsOpenSubspace B S hS W)
    (ψ : U.toFunctor ⟶ V.toFunctor) [IsIso ψ] (hψ : ψ ≫ V.ι = U.ι ≫ f)
    (hUdense : Dense (Set.range (pointsMap B S hS U.toFunctor U.ι)))
    (hWV : W ≤ V) (hfin : IsFinite B S hS (pullback.snd f W.ι)) :
    IsIso (pullback.snd f W.ι) := by
  have hP := isAlgebraicSpace_pullback B S hS f W.ι hX hW.1 hY
  obtain ⟨t, ht, sq⟩ := exists_section_of_isIso_restriction B S hS f ψ hψ hWV
  have hfst : IsOpenImmersion B S hS (pullback.fst f W.ι) :=
    (MorphismProperty.relative_isStableUnderBaseChange _).of_isPullback
      (IsPullback.of_hasPullback f W.ι).flip hW.2
  have htopen : IsOpenImmersion B S hS t :=
    (MorphismProperty.relative_isStableUnderBaseChange _).of_isPullback sq hU.2
  have hrange : Set.range (pointsMap B S hS W.toFunctor t) =
      (pointsMap B S hS (pullback f W.ι) (pullback.fst f W.ι)) ⁻¹'
        Set.range (pointsMap B S hS U.toFunctor U.ι) := by
    simpa only [Set.image_univ, Set.preimage_univ] using
      (preimage_image_pointsMap_of_isPullback B S hS sq Set.univ).symm
  exact isIso_of_isOpenImmersion_section_of_dense B S hS hP hW.1 _ t ht htopen
    (hrange ▸ hUdense.preimage (isOpenMap_pointsMap_of_isOpenImmersion B S hS _ hfst))
    (isSeparated_of_isFinite B S hS _ hP hW.1 hfin)

/-- Two dense open subspaces contain a common dense open subspace. -/
private theorem exists_dense_isOpenSubspace_le {Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hY : IsAlgebraicSpace B S hS Y) {V₁ V₂ : Subfunctor Y} (hV₁ : IsOpenSubspace B S hS V₁)
    (hV₂ : IsOpenSubspace B S hS V₂)
    (hd₁ : Dense (Set.range (pointsMap B S hS V₁.toFunctor V₁.ι)))
    (hd₂ : Dense (Set.range (pointsMap B S hS V₂.toFunctor V₂.ι))) :
    ∃ W : Subfunctor Y, IsOpenSubspace B S hS W ∧
      Dense (Set.range (pointsMap B S hS W.toFunctor W.ι)) ∧ W ≤ V₁ ∧ W ≤ V₂ := by
  have ho₂ := isOpen_range_pointsMap_of_isOpenImmersion B S hS V₂.ι hV₂.2
  obtain ⟨W, hW, h⟩ := exists_isOpenSubspace_range_pointsMap_eq B S hS hY _
    ((isOpen_range_pointsMap_of_isOpenImmersion B S hS V₁.ι hV₁.2).inter ho₂)
  exact ⟨W, hW, h ▸ hd₁.inter_of_isOpen_right hd₂ ho₂,
    le_of_range_pointsMap_ι_subset B S hS hV₁ (h.subset.trans Set.inter_subset_left),
    le_of_range_pointsMap_ι_subset B S hS hV₂ (h.subset.trans Set.inter_subset_right)⟩

/-- A morphism that is finite over a subspace `V` is finite over every subspace of `V`. -/
private theorem isFinite_pullback_snd_of_le {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (f : X ⟶ Y)
    {V W : Subfunctor Y} (hWV : W ≤ V) (h : IsFinite B S hS (pullback.snd f V.ι)) :
    IsFinite B S hS (pullback.snd f W.ι) := by
  have hcond : pullback.fst f W.ι ≫ f = (pullback.snd f W.ι ≫ Subfunctor.homOfLe hWV) ≫ V.ι := by
    rw [Category.assoc, Subfunctor.homOfLe_ι, pullback.condition]
  refine isFinite_of_isPullback B S hS (.of_right (h₁₁ := pullback.lift _ _ hcond)
    (h₁₂ := pullback.fst f V.ι) (h₂₁ := Subfunctor.homOfLe hWV) (h₂₂ := V.ι) (v₁₃ := f) ?_
    (pullback.lift_snd _ _ _) (.of_hasPullback f V.ι)) h
  simpa only [pullback.lift_fst, Subfunctor.homOfLe_ι] using IsPullback.of_hasPullback f W.ι

/-! ### Birational morphisms -/

/-- **Stacks 0BBF**.  Let `f : X ⟶ Y` be a birational morphism of decent algebraic spaces with
finitely many irreducible components.  Let `f` be quasi-compact or separated, and let `f` be
locally of finite type with `Y` reduced, or locally of finite presentation.  Then there is a dense
open subspace `V ⊆ Y` such that `f⁻¹(V) ⟶ V` is an isomorphism. -/
@[stacks 0BBF]
theorem exists_isDenseOpenSubspace_isIso_pullback_snd_of_isBirational
    {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hX : IsAlgebraicSpace B S hS X) (hY : IsAlgebraicSpace B S hS Y)
    (hdecentX : IsDecentSpace B S hS X) (hdecentY : IsDecentSpace B S hS Y)
    (hfiniteX : (letI := pointTopology B S hS X
      (irreducibleComponents (points B S hS X)).Finite))
    (hfiniteY : (letI := pointTopology B S hS Y
      (irreducibleComponents (points B S hS Y)).Finite))
    (f : X ⟶ Y)
    (hbir : IsBirational B S hS hX hY hdecentX hdecentY hfiniteX hfiniteY f)
    (hqc_or_sep : IsQuasiCompact B S hS f ∨ IsSeparated B S hS f)
    (hfin : (IsLocallyOfFiniteType B S hS f ∧
        HasEtaleLocalProperty B S hS Y
          (fun Z : Scheme.{u} ↦ _root_.AlgebraicGeometry.IsReduced Z)) ∨
      IsLocallyOfFinitePresentation B S hS f) :
    ∃ V : Subfunctor Y,
      IsOpenSubspace B S hS V ∧
        Dense (Set.range (pointsMap B S hS V.toFunctor V.ι)) ∧
          IsIso (pullback.snd f V.ι) := by
  have hLft : IsLocallyOfFiniteType B S hS f :=
    hfin.elim (·.1) (isLocallyOfFiniteType_of_isLocallyOfFinitePresentation B S hS)
  have hXzero : {x : points B S hS X | localRingDimension B S hS x = 0}.Finite :=
    (IsDecentWithFinitelyManyComponents.hasQuasiCompactGenericDenseOpenScheme B S hS hX
      ⟨hdecentX, hfiniteX⟩).hasFiniteCodimensionZeroPoints B S hS hX
  have hYzero : {y : points B S hS Y | localRingDimension B S hS y = 0}.Finite :=
    (IsDecentWithFinitelyManyComponents.hasQuasiCompactGenericDenseOpenScheme B S hS hY
      ⟨hdecentY, hfiniteY⟩).hasFiniteCodimensionZeroPoints B S hS hY
  obtain ⟨V₀, hV₀, hV₀dense, hV₀finite⟩ :=
    exists_isDenseOpenSubspace_isFinite_pullback_snd B S hS hX hY f hLft hdecentY hXzero hYzero
      (preimage_codimensionZeroPoints_of_isBirational B S hS hX hY hdecentX hdecentY
        hfiniteX hfiniteY f hbir)
      hqc_or_sep
  obtain ⟨U, V, ψ, hU, hV, hUdense, hVdense, hψ, hψiso⟩ :=
    exists_dense_isOpenSubspace_isIso_of_isBirational B S hS hX hY hdecentX hdecentY
      hfiniteX hfiniteY f hbir hfin
  have : IsIso ψ := hψiso
  obtain ⟨W, hW, hWdense, hW₀, hWV⟩ :=
    exists_dense_isOpenSubspace_le B S hS hY hV₀ hV hV₀dense hVdense
  exact ⟨W, hW, hWdense, isIso_pullback_snd_of_isIso_restriction B S hS hX hY f hU hW ψ
    hψ hUdense hWV (isFinite_pullback_snd_of_le B S hS f hW₀ hV₀finite)⟩

end AlgebraicGeometry.Space

end

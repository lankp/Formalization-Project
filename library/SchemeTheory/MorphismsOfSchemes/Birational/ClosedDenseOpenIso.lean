/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/BirationalDenseOpenIso/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import SchemeTheory.MorphismsOfSchemes.Birational.DenseOpenIso
public import SchemeTheory.MorphismsOfSchemes.Birational.GenericBaseChange
public import Preliminaries.Tags.StacksAttribute

/-!
# A closed birational morphism is an isomorphism over a dense open

Let `f : X ⟶ Y` be a birational morphism of schemes with finitely many irreducible components. Let
`f` be locally of finite presentation, or locally of finite type with `Y` reduced.

## Main results

* `AlgebraicGeometry.preimage_genericPoints_eq_genericPoints_of_isBirational`: the preimage of the
  generic points of `Y` is the set of generic points of `X`.
* `AlgebraicGeometry.exists_dense_open_isIso_morphismRestrict_of_isClosedMap`: if `f` is closed,
  then it is an isomorphism over a dense open of `Y`.
* `AlgebraicGeometry.exists_dense_open_isIso_morphismRestrict_of_isIntegralHom`: the same for `f`
  integral.

## References

* [Stacks Project, Tag 0BAC](https://stacks.math.columbia.edu/tag/0BAC)
-/

@[expose] public section

open CategoryTheory TopologicalSpace

universe u

namespace AlgebraicGeometry

/-- Let `f : X ⟶ Y` be a birational morphism of schemes with finitely many irreducible components.
The preimage of the generic points of `Y` is the set of generic points of `X`. -/
theorem preimage_genericPoints_eq_genericPoints_of_isBirational {X Y : Scheme.{u}} (f : X ⟶ Y)
    [Finite (irreducibleComponents X)] [Finite (irreducibleComponents Y)]
    (hf : IsBirational f) : f ⁻¹' genericPoints Y = genericPoints X := by
  ext x
  refine ⟨fun hx ↦ ?_, fun hx ↦ hf.bijOn.1 hx⟩
  obtain ⟨η, hη, hηf⟩ := hf.bijOn.2.2 hx
  let y₀ := IsLocalRing.closedPoint (Y.presheaf.stalk (f x))
  obtain ⟨z, hzx, hzy⟩ := Scheme.Pullback.exists_preimage_pullback
    (f := f) (g := Y.fromSpecStalk (f x)) x y₀ (by simp [y₀])
  obtain ⟨z', hz'η, hz'y⟩ := Scheme.Pullback.exists_preimage_pullback
    (f := f) (g := Y.fromSpecStalk (f x)) η y₀ (by simpa [y₀] using hηf)
  have := isIso_pullback_snd_fromSpecStalk_of_isBirational f hf (f x) hx
  obtain rfl : z = z' := (ConcreteCategory.bijective_of_isIso
    (Limits.pullback.snd f (Y.fromSpecStalk (f x))).base).1 (hzy.trans hz'y.symm)
  exact (hz'η.symm.trans hzx) ▸ hη

/-- A dense open of a space with finitely many irreducible components contains the generic points.
-/
private theorem genericPoints_subset_of_dense_open {T : Type*} [TopologicalSpace T]
    (hfin : (irreducibleComponents T).Finite) (U : Opens T) (hU : Dense (U : Set T)) :
    genericPoints T ⊆ U := by
  intro x hx
  let Z : Set T := closure {x}
  have hZ : Z ∈ irreducibleComponents T := hx
  let O : Set T := (⋃₀ (irreducibleComponents T \ {Z}))ᶜ
  have hOne : O.Nonempty := by
    rw [← closure_nonempty_iff, closure_sUnion_irreducibleComponents_sdiff_singleton hfin Z hZ]
    exact hZ.1.nonempty
  obtain ⟨z, hzU, hzO⟩ := hU.exists_mem_open
    (hfin.sdiff.isClosed_sUnion fun W hW ↦
      isClosed_of_mem_irreducibleComponents W hW.1).isOpen_compl hOne
  have hzZ : z ∈ Z := by
    rw [← closure_sUnion_irreducibleComponents_sdiff_singleton hfin Z hZ]
    exact subset_closure hzO
  exact (specializes_iff_forall_open.mp (specializes_iff_mem_closure.mpr hzZ)) U U.2 hzU

/-- Let `f` restrict to an isomorphism `U ≅ V` of opens. If `W ≤ V` and `f⁻¹W ≤ U`, then `f` is an
isomorphism over `W`. -/
private theorem isIso_morphismRestrict_of_isIso_resLE {X Y : Scheme.{u}} (f : X ⟶ Y)
    (U : X.Opens) (V : Y.Opens) (hUV : U ≤ f ⁻¹ᵁ V) [IsIso (f.resLE V U hUV)] (W : Y.Opens)
    (hWV : W ≤ V) (hWU : f ⁻¹ᵁ W ≤ U) : IsIso (f ∣_ W) := by
  have hcomp : (f ∣_ W) ≫ Y.homOfLE hWV = X.homOfLE hWU ≫ f.resLE V U hUV := by
    rw [f.map_resLE, ← f.resLE_eq_morphismRestrict, f.resLE_map]
  have : IsOpenImmersion ((f ∣_ W) ≫ Y.homOfLE hWV) := by
    rw [hcomp]
    infer_instance
  refine (isIso_iff_isOpenImmersion_and_surjective _).mpr
    ⟨IsOpenImmersion.of_comp (f ∣_ W) (Y.homOfLE hWV), ⟨fun y ↦ ?_⟩⟩
  obtain ⟨x, hx⟩ := (ConcreteCategory.bijective_of_isIso (f.resLE V U hUV).base).2
    ⟨y.1, hWV y.2⟩
  have hxy : f x.1 = y.1 := by
    rw [← f.coe_resLE_apply hUV x]
    exact congrArg Subtype.val hx
  refine ⟨⟨x.1, ?_⟩, ?_⟩
  · change f x.1 ∈ W
    rw [hxy]
    exact y.2
  · exact Subtype.ext ((morphismRestrict_base_coe f W _).trans hxy)

/-- Let `f : X ⟶ Y` be a closed birational morphism of schemes with finitely many irreducible
components. If `f` is locally of finite presentation, or locally of finite type with `Y` reduced,
then it is an isomorphism over a dense open of `Y`. -/
theorem exists_dense_open_isIso_morphismRestrict_of_isClosedMap {X Y : Scheme.{u}} (f : X ⟶ Y)
    [Finite (irreducibleComponents X)] [Finite (irreducibleComponents Y)]
    (hf : IsBirational f) (hclosed : IsClosedMap f.base)
    (hfin : (LocallyOfFiniteType f ∧ IsReduced Y) ∨ LocallyOfFinitePresentation f) :
    ∃ W : Y.Opens, Dense (W : Set Y) ∧ IsIso (f ∣_ W) := by
  obtain ⟨U, V, hUV, hU, hV, hiso⟩ := exists_dense_opens_isIso_resLE_of_isBirational f hf hfin
  let W : Y.Opens := ⟨(V : Set Y) ∩ (f '' (U : Set X)ᶜ)ᶜ,
    V.2.inter (hclosed _ U.2.isClosed_compl).isOpen_compl⟩
  have hgenW : genericPoints Y ⊆ W := by
    intro y hy
    refine ⟨genericPoints_subset_of_dense_open (Set.toFinite _) V hV hy, ?_⟩
    rintro ⟨x, hxU, rfl⟩
    refine hxU (genericPoints_subset_of_dense_open (Set.toFinite _) U hU ?_)
    rw [← preimage_genericPoints_eq_genericPoints_of_isBirational f hf]
    exact hy
  have hW : Dense (W : Set Y) := by
    rw [dense_iff_closure_eq]
    refine Set.Subset.antisymm (Set.subset_univ _) ?_
    rw [← genericPoints.closure]
    exact closure_mono hgenW
  exact ⟨W, hW, isIso_morphismRestrict_of_isIso_resLE f U V hUV W (fun y hy ↦ hy.1)
    fun x hx ↦ Classical.byContradiction fun hxU ↦ hx.2 ⟨x, hxU, rfl⟩⟩

/-- Let `f : X ⟶ Y` be an integral birational morphism of schemes with finitely many irreducible
components. If `f` is locally of finite presentation, or locally of finite type with `Y` reduced,
then it is an isomorphism over a dense open of `Y`. -/
theorem exists_dense_open_isIso_morphismRestrict_of_isIntegralHom {X Y : Scheme.{u}} (f : X ⟶ Y)
    [Finite (irreducibleComponents X)] [Finite (irreducibleComponents Y)] [IsIntegralHom f]
    (hf : IsBirational f)
    (hfin : (LocallyOfFiniteType f ∧ IsReduced Y) ∨ LocallyOfFinitePresentation f) :
    ∃ W : Y.Opens, Dense (W : Set Y) ∧ IsIso (f ∣_ W) :=
  exists_dense_open_isIso_morphismRestrict_of_isClosedMap f hf
    (MorphismProperty.universally_le (topologically @IsClosedMap) f
      UniversallyClosed.universally_isClosedMap) hfin

end AlgebraicGeometry

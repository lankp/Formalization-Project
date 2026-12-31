/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/LiftInvertible/ClosedUnion.lean and
StacksFrontier/AlgebraicGeometry/LiftInvertible/ClosedUnionGlue.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; two files in one, reduced to the
declarations that this library needs; proofs; names of modules.
-/
module

public import SchemeTheory.Varieties.LiftInvertible.ClosedCover
public import SchemeTheory.Varieties.LiftInvertible.Surjective

/-!
# Lifting invertible sheaves from closed subschemes in dimension one

Let `X` be a scheme whose underlying space is Noetherian of dimension at most one. Every invertible
sheaf on a closed subscheme `Z` of `X` is the pullback of an invertible sheaf on `X`.

The closed subscheme `Z` and the irreducible components of `X` that it does not contain meet in a
finite discrete set. The invertible sheaf on `Z` and the structure sheaf on these components are
glued on the scheme-theoretic union, which has the underlying space of `X`.

## Main results

* `exists_invertible_of_closed_cover`: invertible sheaves on the members of a
  finite closed cover of `X`, any two of which meet in a discrete space, glue.
* `exists_modulePullback_iso_of_isClosedImmersion_of_topologicalKrullDim_le_one`: the
  lifting.

## References

* [Stacks, Tag 09NY]
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory Set TopologicalSpace Topology
open RingedSpaceModuleAdjunction

universe v u

namespace DCAG.LiftInvertible

/-! ### The irreducible components that a closed subset does not contain -/

section Topology

variable {X : Type u} [TopologicalSpace X]

/-- In a Noetherian sober space of dimension at most one, a closed subset `R` and the union `S` of
the irreducible components that `R` does not contain cover the space and meet in a discrete
set. -/
theorem exists_isClosed_union_eq_univ_discreteTopology_inter [T0Space X] [NoetherianSpace X]
    [QuasiSober X] (hdim : topologicalKrullDim X ≤ 1) {R : Set X} (hR : IsClosed R) :
    ∃ S : Set X, IsClosed S ∧ R ∪ S = univ ∧ DiscreteTopology ↥(R ∩ S) := by
  let K : Set (Set X) := {C | C ∈ irreducibleComponents X ∧ ¬ C ⊆ R}
  have hK : K.Finite := NoetherianSpace.finite_irreducibleComponents.subset fun C hC ↦ hC.1
  have hcl (C) (hC : C ∈ K) : IsClosed C := isClosed_of_mem_irreducibleComponents C hC.1
  have hsub (C) (hC : C ∈ K) : ∀ D ∈ irreducibleComponents X, ¬ D ⊆ R ∩ C := fun D hD h ↦
    hC.2 ((hD.2 hC.1.1 (h.trans inter_subset_right)).trans (h.trans inter_subset_left))
  have hfin : (R ∩ ⋃₀ K).Finite := by
    rw [sUnion_eq_biUnion, inter_iUnion₂]
    exact hK.biUnion fun C hC ↦ DCAG.Topology.Dimension.finite_of_not_irreducibleComponent_subset
      hdim (hR.inter (hcl C hC)) (hsub C hC)
  have hpt (x) (hx : x ∈ R ∩ ⋃₀ K) : IsClosed ({x} : Set X) := by
    obtain ⟨hxR, C, hC, hxC⟩ := hx
    exact DCAG.Topology.Dimension.isClosed_singleton_of_not_irreducibleComponent_subset
      hdim (hR.inter (hcl C hC)) (hsub C hC) ⟨hxR, hxC⟩
  refine ⟨⋃₀ K, hK.isClosed_sUnion hcl, eq_univ_of_forall fun x ↦ ?_, ?_⟩
  · by_cases h : irreducibleComponent x ⊆ R
    · exact Or.inl (h mem_irreducibleComponent)
    · exact Or.inr ⟨irreducibleComponent x,
        ⟨irreducibleComponent_mem_irreducibleComponents x, h⟩, mem_irreducibleComponent⟩
  · have := hfin.to_subtype
    have : T1Space ↥(R ∩ ⋃₀ K) := ⟨fun x ↦ by
      rw [← Subtype.val_injective.preimage_image {x}, image_singleton]
      exact (hpt x x.2).preimage continuous_subtype_val⟩
    infer_instance

end Topology

/-! ### Closed covers -/

section ClosedCover

variable {ι : Type v} {X : Scheme.{u}} {Z : ι → Scheme.{u}} (f : ∀ i, Z i ⟶ X)

/-- The morphism from `Z i` to the scheme-theoretic union of the `Z i`. -/
noncomputable def unionLift (i : ι) : Z i ⟶ (⨅ i, Scheme.Hom.ker (f i)).subscheme :=
  IsClosedImmersion.lift (⨅ i, Scheme.Hom.ker (f i)).subschemeι (f i)
    ((Scheme.IdealSheafData.ker_subschemeι _).trans_le (iInf_le _ i))

/-- The morphism from `Z i` to the scheme-theoretic union, followed by the inclusion of the union,
is `f i`. -/
@[reassoc (attr := simp)]
theorem unionLift_subschemeι (i : ι) :
    unionLift f i ≫ (⨅ i, Scheme.Hom.ker (f i)).subschemeι = f i :=
  IsClosedImmersion.lift_fac _ _ _

variable [∀ i, IsClosedImmersion (f i)]

/-- If the morphisms `f i` are closed immersions, then so is the morphism from `Z i` to the
scheme-theoretic union. -/
instance isClosedImmersion_unionLift (i : ι) : IsClosedImmersion (unionLift f i) :=
  have : IsClosedImmersion (unionLift f i ≫ (⨅ i, Scheme.Hom.ker (f i)).subschemeι) := by
    rw [unionLift_subschemeι]
    infer_instance
  IsClosedImmersion.of_comp _ (⨅ i, Scheme.Hom.ker (f i)).subschemeι

omit [∀ i, IsClosedImmersion (f i)] in
/-- The kernels of the morphisms from the schemes `Z i` to their scheme-theoretic union have zero
intersection. -/
theorem iInf_ker_unionLift : (⨅ i, Scheme.Hom.ker (unionLift f i)) = ⊥ := by
  refine DCAG.IdealSheafData.eq_of_map_subschemeι_eq _ ?_
  rw [Scheme.IdealSheafData.map_bot, Scheme.IdealSheafData.ker_subschemeι,
    (Scheme.IdealSheafData.map_gc _).u_iInf]
  simp only [Scheme.IdealSheafData.map_ker, unionLift_subschemeι]

omit [∀ i, IsClosedImmersion (f i)] in
/-- Let the underlying space of `X` be Noetherian of dimension at most one, and let finitely many
closed subschemes, any two of which meet in a discrete space, cover `X`. Then invertible sheaves on
them are the pullbacks of an invertible sheaf on `X`. -/
theorem exists_invertible_of_closed_cover [Finite ι] [NoetherianSpace X]
    (hf : ∀ i, IsClosedImmersion (f i)) (hdim : topologicalKrullDim X ≤ 1)
    (hcover : ∀ x : X, ∃ i z, f i z = x)
    (hdiscrete : ∀ i j, i ≠ j → DiscreteTopology (↥(range (f i) ∩ range (f j) : Set X)))
    (L : ∀ i, (Z i).Modules)
    (hL : ∀ i, DCAG.SheafOfModules.IsInvertible (Z i).presheaf (Z i).ringCatSheaf.2
      (L i)) :
    ∃ (M : X.Modules)
      (_ : DCAG.SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 M),
      ∀ i, Nonempty ((modulePullback (f i).toLRSHom.toShHom).obj M ≅ L i) := by
  set k := (⨅ i, Scheme.Hom.ker (f i)).subschemeι
  have hk (i z) : k (unionLift f i z) = f i z :=
    congrArg (fun q ↦ q z) (unionLift_subschemeι f i)
  have hcov (x) : ∃ i z, unionLift f i z = x := by
    obtain ⟨i, z, hz⟩ := hcover (k x)
    exact ⟨i, z, k.isClosedEmbedding.injective ((hk i z).trans hz)⟩
  have hdisc (i j) (h : i ≠ j) :
      DiscreteTopology (↥(range (unionLift f i) ∩ range (unionLift f j))) := by
    have := hdiscrete i j h
    have hmaps : MapsTo k (range (unionLift f i) ∩ range (unionLift f j))
        (range (f i) ∩ range (f j)) := by
      rintro _ ⟨⟨z, rfl⟩, z', hz'⟩
      exact ⟨⟨z, (hk i z).symm⟩, z', (hk j z').symm.trans (congrArg k hz')⟩
    exact (k.isClosedEmbedding.isEmbedding.restrict hmaps).discreteTopology
  obtain ⟨N, hN, e⟩ :=
    DCAG.ClosedCoverKer.exists_invertible_of_closed_cover_discrete_intersections_of_iInf_ker_eq_bot
      _ (unionLift f) hcov hdisc (iInf_ker_unionLift f) L
  obtain ⟨M, hM, ⟨e'⟩⟩ := exists_modulePullback_iso_of_surjective k
    (fun x ↦ let ⟨i, z, hz⟩ := hcover x; ⟨unionLift f i z, (hk i z).trans hz⟩) hdim N hN
  exact ⟨M, hM, fun i ↦ DCAG.ClosedCoverKer.nonempty_pullback_iso_of_comp_eq
    (unionLift_subschemeι f i) e' (e i).some⟩

end ClosedCover

/-- **[Stacks, Tag 09NY]** An invertible sheaf on a closed subscheme of a scheme, whose underlying
space is Noetherian of dimension at most one, is the pullback of an invertible sheaf on the
scheme. -/
@[stacks 09NY]
theorem exists_modulePullback_iso_of_isClosedImmersion_of_topologicalKrullDim_le_one
    (X Z : Scheme.{u}) (i : Z ⟶ X) [IsClosedImmersion i]
    [NoetherianSpace X] (hdim : topologicalKrullDim X ≤ 1)
    (L : SheafOfModules.{u} (structureSheafRing Z.toRingedSpace))
    [DCAG.SheafOfModules.IsInvertible Z.presheaf
      (Presheaf.isSheaf_comp_of_isSheaf _ _ (forget₂ CommRingCat RingCat) Z.IsSheaf) L] :
    ∃ (M : SheafOfModules.{u} (structureSheafRing X.toRingedSpace))
      (_ : DCAG.SheafOfModules.IsInvertible X.presheaf
        (Presheaf.isSheaf_comp_of_isSheaf _ _ (forget₂ CommRingCat RingCat) X.IsSheaf) M),
      Nonempty ((modulePullback i.toLRSHom.toShHom).obj M ≅ L) := by
  obtain ⟨S, hS, hiS, hdisc⟩ :=
    exists_isClosed_union_eq_univ_discreteTopology_inter hdim i.isClosedEmbedding.isClosed_range
  let J := Scheme.IdealSheafData.vanishingIdeal (X := X) ⟨S, hS⟩
  have hJ : range J.subschemeι = S :=
    J.range_subschemeι.trans (Scheme.IdealSheafData.coe_support_vanishingIdeal _)
  let W : Bool → Scheme.{u} := Bool.rec J.subscheme Z
  let f : ∀ b, W b ⟶ X := Bool.rec J.subschemeι i
  let N : ∀ b, (W b).Modules := Bool.rec (SheafOfModules.unit J.subscheme.ringCatSheaf) L
  have hf : ∀ b, IsClosedImmersion (f b) := Bool.rec (inferInstanceAs
    (IsClosedImmersion J.subschemeι)) (inferInstanceAs (IsClosedImmersion i))
  have hN : ∀ b, DCAG.SheafOfModules.IsInvertible (W b).presheaf (W b).ringCatSheaf.2
      (N b) := Bool.rec (DCAG.SheafOfModules.isInvertible_unit _ _) ‹_›
  refine (exists_invertible_of_closed_cover (Z := W) f hf hdim (fun x ↦ ?_)
    (Bool.forall_bool.2 ⟨Bool.forall_bool.2 ⟨fun h ↦ (h rfl).elim, fun _ ↦ ?_⟩,
      Bool.forall_bool.2 ⟨fun _ ↦ ?_, fun h ↦ (h rfl).elim⟩⟩) N hN).imp fun M ⟨hM, e⟩ ↦ ⟨hM, e true⟩
  · obtain ⟨z, hz⟩ | hx := (hiS.ge (mem_univ x))
    · exact ⟨true, z, hz⟩
    · obtain ⟨z, hz⟩ := hJ.ge hx
      exact ⟨false, z, hz⟩
  · change DiscreteTopology (range J.subschemeι ∩ range i : Set X)
    rwa [hJ, inter_comm]
  · change DiscreteTopology (range i ∩ range J.subschemeι : Set X)
    rwa [hJ]

end DCAG.LiftInvertible

/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/GroupScheme/OverField/IdentityComponent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import SchemeTheory.Schemes.Properties.ReducedClosedSubscheme
public import SchemeTheory.Varieties.Geometric.IrreducibleComponentsBaseChange

/-!
# The irreducible component through the identity of a group scheme

A group scheme over a field has exactly one irreducible component containing its identity.

## Main definitions

* `AlgebraicGeometry.componentIdeal` is the reduced ideal sheaf cutting out an irreducible
  component.
* `AlgebraicGeometry.componentOver` is an irreducible component of a scheme over `S`, with its
  reduced structure, as a scheme over `S`, and `AlgebraicGeometry.componentOverι` its inclusion.

## Main results

* `AlgebraicGeometry.existsUnique_irreducibleComponent_containing_identity` gives the unique
  irreducible component through the identity of a group scheme over a field.

## References

* [Stacks Project, Tag 047M](https://stacks.math.columbia.edu/tag/047M)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CartesianMonoidalCategory MonObj
open scoped CategoryTheory.MonObj CategoryTheory.MonoidalCategory

namespace AlgebraicGeometry

universe u

/-- The ideal sheaf cutting out an irreducible component of a scheme, with its reduced
structure. -/
noncomputable def componentIdeal {X : Scheme.{u}} (Z : Set X)
    (hZ : Z ∈ irreducibleComponents X) : X.IdealSheafData :=
  Scheme.IdealSheafData.vanishingIdeal
    ⟨Z, isClosed_of_mem_irreducibleComponents Z hZ⟩

/-- The ideal sheaf of an irreducible component has that component as its support. -/
@[simp]
theorem coe_support_componentIdeal {X : Scheme.{u}} (Z : Set X)
    (hZ : Z ∈ irreducibleComponents X) : ((componentIdeal Z hZ).support : Set X) = Z := by
  simp [componentIdeal, Scheme.IdealSheafData.coe_support_vanishingIdeal]

section Component

variable {X S : Scheme.{u}} (f : X ⟶ S) (Z : irreducibleComponents X)

/-- An irreducible component of a scheme over `S`, with its reduced structure, as a scheme over
`S`. -/
noncomputable abbrev componentOver : Over S :=
  Over.mk ((componentIdeal Z.1 Z.2).subschemeι ≫ f)

/-- The inclusion of an irreducible component of a scheme over `S`, as a morphism over `S`. -/
noncomputable abbrev componentOverι : componentOver f Z ⟶ Over.mk f :=
  Over.homMk (componentIdeal Z.1 Z.2).subschemeι

/-- The image of the inclusion of an irreducible component is the component. -/
theorem range_componentOverι_left : Set.range (componentOverι f Z).left = (Z : Set X) :=
  (Scheme.IdealSheafData.range_subschemeι _).trans (coe_support_componentIdeal Z.1 Z.2)

/-- An irreducible component is reduced. -/
instance isReduced_componentOver_left : IsReduced (componentOver f Z).left :=
  Scheme.IdealSheafData.isReduced_subscheme_vanishingIdeal _

/-- The space of the reduced scheme on an irreducible component is irreducible. -/
instance irreducibleSpace_componentOver_left : IrreducibleSpace (componentOver f Z).left :=
  (((componentIdeal Z.1 Z.2).subschemeι.isClosedEmbedding.isEmbedding.toHomeomorph.trans
    (Homeomorph.setCongr (range_componentOverι_left f Z))).irreducibleSpace_iff).2
      (Subtype.irreducibleSpace Z.2.1)

variable {f Z} in
/-- A morphism over `S` from a reduced scheme factors through an irreducible component which
contains its image. -/
theorem exists_comp_componentOverι_eq {A : Over S} [IsReduced A.left] (a : A ⟶ Over.mk f)
    (h : Set.range a.left ⊆ (Z : Set X)) :
    ∃ b : A ⟶ componentOver f Z, b ≫ componentOverι f Z = a := by
  obtain ⟨g, hg⟩ := (Scheme.IdealSheafData.exists_lift_subschemeι_iff_range_subset_support
    (componentIdeal Z.1 Z.2) a.left).2 (by rwa [coe_support_componentIdeal])
  exact ⟨Over.homMk g ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ f) hg).trans (Over.w a))),
    Over.OverMorphism.ext hg⟩

end Component

section GroupScheme

variable {k : Type u} [Field k] {G : Scheme.{u}} (f : G ⟶ Spec (.of k)) [GrpObj (Over.mk f)]

/-- The unit scheme over the spectrum of a field has only the closed point. -/
theorem tensorUnit_left_eq_closedPoint (s : (𝟙_ (Over (Spec (.of k)))).left) :
    s = IsLocalRing.closedPoint k :=
  Subsingleton.elim (α := PrimeSpectrum k) _ _

/-- The unit scheme over the spectrum of a field is reduced. -/
instance isReduced_tensorUnit_left : IsReduced (𝟙_ (Over (Spec (.of k)))).left :=
  inferInstanceAs (IsReduced (Spec (.of k)))

variable {f} in
/-- The identity section of a group scheme over a field factors through an irreducible component
which contains the identity point. -/
theorem exists_comp_componentOverι_eq_one {Z : irreducibleComponents G}
    (hZ : (η[Over.mk f]).left (IsLocalRing.closedPoint k) ∈ (Z : Set G)) :
    ∃ e : 𝟙_ (Over (Spec (.of k))) ⟶ componentOver f Z, e ≫ componentOverι f Z = η[Over.mk f] :=
  exists_comp_componentOverι_eq _ (by
    rintro _ ⟨s, rfl⟩
    rwa [tensorUnit_left_eq_closedPoint s])

/-- Over an algebraically closed field, two irreducible components of a group scheme that both
contain the identity point coincide. -/
private theorem irreducibleComponent_eq_of_isAlgClosed [IsAlgClosed k]
    {Z₁ Z₂ : irreducibleComponents G}
    (h₁ : (η[Over.mk f]).left (IsLocalRing.closedPoint k) ∈ (Z₁ : Set G))
    (h₂ : (η[Over.mk f]).left (IsLocalRing.closedPoint k) ∈ (Z₂ : Set G)) : Z₁ = Z₂ := by
  obtain ⟨e₁, he₁⟩ := exists_comp_componentOverι_eq_one h₁
  obtain ⟨e₂, he₂⟩ := exists_comp_componentOverι_eq_one h₂
  have : GeometricallyIrreducible (componentOver f Z₁).hom :=
    geometricallyIrreducible_of_irreducibleSpace_of_isSepClosed k _ _
  have : IrreducibleSpace (componentOver f Z₁ ⊗ componentOver f Z₂).left :=
    inferInstanceAs (IrreducibleSpace
      ↥(pullback (componentOver f Z₁).hom (componentOver f Z₂).hom))
  let m := (componentOverι f Z₁ ⊗ₘ componentOverι f Z₂) ≫ μ[Over.mk f]
  have hm : IsIrreducible (closure (Set.range m.left)) := by
    rw [← Set.image_univ]
    exact ((IrreducibleSpace.isIrreducible_univ _).image _ m.left.continuous.continuousOn).closure
  have key (Z : irreducibleComponents G) (q : componentOver f Z ⟶ _)
      (hq : q ≫ m = componentOverι f Z) : (Z : Set G) = closure (Set.range m.left) := by
    refine Z.2.eq_of_subset hm fun x hx ↦ subset_closure ?_
    obtain ⟨z, rfl⟩ := (range_componentOverι_left f Z).symm.subset hx
    exact ⟨q.left z, congrArg (fun k : _ ⟶ Over.mk f ↦ k.left z) hq⟩
  refine Subtype.ext ((key Z₁ (lift (𝟙 _) (toUnit _ ≫ e₂)) ?_).trans
    (key Z₂ (lift (toUnit _ ≫ e₁) (𝟙 _)) ?_).symm)
  · simp only [m, lift_map_assoc, Category.id_comp, Category.assoc, he₂, lift_comp_one_right]
  · simp only [m, lift_map_assoc, Category.id_comp, Category.assoc, he₁, lift_comp_one_left]

/-- The identity section of the base change of a group scheme, followed by the projection, is the
identity section of the group scheme. -/
theorem one_left_comp_pullback_fst {X S T : Scheme.{u}} (f : X ⟶ S) (g : T ⟶ S)
    [GrpObj (Over.mk f)] :
    letI : GrpObj (Over.mk (pullback.snd f g)) := Over.grpObjMkPullbackSnd
    (η[Over.mk (pullback.snd f g)]).left ≫ pullback.fst f g = g ≫ (η[Over.mk f]).left := by
  have h : inv (pullback.snd (𝟙 S) g) ≫ pullback.fst (𝟙 S) g = g := by
    rw [IsIso.inv_comp_eq, ← pullback.condition, Category.comp_id]
  rw [Over.grpObjMkPullbackSnd_one, Over.comp_left, Over.ε_pullback_left, Category.assoc]
  exact (congrArg (inv (pullback.snd (𝟙 S) g) ≫ ·) (pullback.lift_fst _ _ _)).trans
    ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ (η[Over.mk f]).left) h))

/-- The projection of the base change of a group scheme along an extension of fields sends the
identity point to the identity point. -/
theorem pullback_fst_one_left_closedPoint (K : Type u) [Field K] [Algebra k K] :
    letI : GrpObj (Over.mk (pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap k K))))) :=
      Over.grpObjMkPullbackSnd
    pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap k K)))
        ((η[Over.mk (pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap k K))))]).left
          (IsLocalRing.closedPoint K)) =
      (η[Over.mk f]).left (IsLocalRing.closedPoint k) := by
  have h := congrArg (fun q ↦ q (IsLocalRing.closedPoint K))
    (one_left_comp_pullback_fst f (Spec.map (CommRingCat.ofHom (algebraMap k K))))
  exact h.trans (congrArg (η[Over.mk f]).left (tensorUnit_left_eq_closedPoint _))

/-- **Stacks Project, Tag 047M.** A group scheme over a field has a unique irreducible
component containing its identity point. -/
@[stacks 047M "identity_component_unique",
  sga "3 VIA 2.4" "(i) irred., base field",
  sga "3 VIA 2.6.1" "Clause (i), special case",
  sga "3 VIA 2.6.5" "(a)"]
theorem existsUnique_irreducibleComponent_containing_identity :
    ∃! Z : irreducibleComponents G,
      (η[Over.mk f]).left (IsLocalRing.closedPoint k) ∈ (Z : Set G) := by
  let Ω := AlgebraicClosure k
  let g := Spec.map (CommRingCat.ofHom (algebraMap k Ω))
  let : GrpObj (Over.mk (pullback.snd f g)) := Over.grpObjMkPullbackSnd
  have hbc (W : irreducibleComponents G)
      (hW : (η[Over.mk f]).left (IsLocalRing.closedPoint k) ∈ (W : Set G)) :
      ∃ D : irreducibleComponents ↥(pullback f g),
        (η[Over.mk (pullback.snd f g)]).left (IsLocalRing.closedPoint Ω) ∈
            (D : Set ↥(pullback f g)) ∧
          (pullback.fst f g).base '' D = W := by
    obtain ⟨D, hD, hmem⟩ := Set.mem_sUnion.1
      ((preimage_irreducibleComponent_eq_sUnion k Ω G f (W : Set G) W.2).subset
        (Set.mem_preimage.2 ((pullback_fst_one_left_closedPoint f Ω).symm ▸ hW)))
    exact ⟨⟨D, hD.1⟩, hmem, (mapsTo_irreducibleComponents_baseChange k Ω G f hD.1).eq_of_subset
      W.2.1 (Set.image_subset_iff.2 hD.2)⟩
  refine ⟨⟨_, irreducibleComponent_mem_irreducibleComponents _⟩, mem_irreducibleComponent,
    fun W hW ↦ ?_⟩
  obtain ⟨D₁, hD₁, h₁⟩ := hbc W hW
  obtain ⟨D₂, hD₂, h₂⟩ := hbc ⟨_, irreducibleComponent_mem_irreducibleComponents _⟩
    mem_irreducibleComponent
  obtain rfl := irreducibleComponent_eq_of_isAlgClosed (pullback.snd f g) hD₁ hD₂
  exact Subtype.ext (h₁.symm.trans h₂)

end GroupScheme

end AlgebraicGeometry

end

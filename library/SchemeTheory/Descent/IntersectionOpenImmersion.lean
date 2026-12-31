/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Descent/IntersectionOpenImmersion.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.Descent.IntersectionOpenImage
public import SchemeTheory.MoreOnGroupoidSchemes.SubsetLocallyRingedSpaceFunctorial

/-!
# The canonical map of an intersection is an open immersion on opens

Let $X$ be an ind-quasi-affine scheme, $E \subseteq X$ an intersection of a nonempty family of
quasi-compact opens, and $j : E \to \operatorname{Spec} \Gamma(E, \mathcal{O}_X|_E)$ the canonical
map. For an open $W$ of $X$ contained in $E$, the restriction of $j$ to $W$ is an open immersion of
schemes with image $j(W)$.

## Main definitions

* `AlgebraicGeometry.ofSubsetHom`: the canonical morphism from the restriction of a locally ringed
  space to a subset.
* `AlgebraicGeometry.subsetΓSpecLift`: the morphism `T ⟶ Spec Γ(E, 𝒪_Y|_E)` defined by a morphism
  `T ⟶ Y` with image in `E`.

## Main results

* `AlgebraicGeometry.isIso_stalkMap_toΓSpec_subsetLocallyRingedSpace`: `j` is an isomorphism on
  stalks.
* `AlgebraicGeometry.injective_toΓSpec_base_subsetLocallyRingedSpace`: `j` is injective.
* `AlgebraicGeometry.isOpenImmersion_subsetΓSpecLift_opensι`: `j` restricts to an open immersion on
  `W`.
* `AlgebraicGeometry.range_subsetΓSpecLift_opensι`: the image of this open immersion is `j(W)`.

## References

* [Stacks Project, Tag 0API](https://stacks.math.columbia.edu/tag/0API)
* [Stacks Project, Tag 0APK](https://stacks.math.columbia.edu/tag/0APK)
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite Topology

universe u v

namespace AlgebraicGeometry

/-- The canonical morphism from the restriction of a locally ringed space to a subset. See also
[EGA, 0 4.1.2]. -/
def ofSubsetHom (X : LocallyRingedSpace.{u}) (E : Set X) :
    subsetLocallyRingedSpace X E ⟶ X where
  toHom := ofSubset X E
  prop x := by
    have h := isIso_ofSubset_stalkMap X E x
    exact isLocalHom_of_isIso ((ofSubset X E).stalkMap x)

/-- The map on global sections of `ofSubsetHom` is the restriction of global functions to the
subset. -/
lemma Γ_map_ofSubsetHom (X : Scheme.{u}) (E : Set X) :
    LocallyRingedSpace.Γ.map (ofSubsetHom X.toLocallyRingedSpace E).op = X.topToSubset E :=
  (X.topToSubset_eq_unit_app E).symm

/-- The canonical morphism from the restriction of a locally ringed space to the whole space is an
isomorphism. -/
lemma isIso_ofSubsetHom_univ (X : LocallyRingedSpace.{u}) :
    IsIso (ofSubsetHom X (Set.univ : Set X)) := by
  have hstalk : ∀ x, IsIso ((ofSubsetHom X (Set.univ : Set X)).stalkMap x) := fun x ↦
    isIso_ofSubset_stalkMap X Set.univ x
  have hemb : IsOpenEmbedding (ofSubsetHom X (Set.univ : Set X)).base.hom :=
    (isOpen_univ (X := X)).isOpenEmbedding_subtypeVal
  have hopen : LocallyRingedSpace.IsOpenImmersion (ofSubsetHom X (Set.univ : Set X)) :=
    LocallyRingedSpace.IsOpenImmersion.of_stalk_iso _ hemb
  have hepi : Epi (ofSubsetHom X (Set.univ : Set X)).base :=
    (TopCat.epi_iff_surjective _).2 fun x ↦ ⟨⟨x, Set.mem_univ x⟩, rfl⟩
  exact LocallyRingedSpace.IsOpenImmersion.to_iso _

/-- For equal morphisms, one stalk map is an isomorphism if the other is. -/
private lemma isIso_stalkMap_of_eq {P Q : PresheafedSpace CommRingCat.{u}} {α β : P ⟶ Q}
    (h : α = β) (x : P) (hα : IsIso (α.stalkMap x)) : IsIso (β.stalkMap x) := h ▸ hα

/-- For an intersection `E` of a nonempty family of quasi-compact opens of an ind-quasi-affine
scheme, the canonical map from `E` to the spectrum of the functions on `E` is an isomorphism on
stalks. -/
lemma isIso_stalkMap_toΓSpec_subsetLocallyRingedSpace (X : Scheme.{u}) [IsIndQuasiAffine X]
    {I : Type v} [Nonempty I] (U : I → X.Opens) (hU : ∀ i, IsCompact (U i : Set X))
    (E : Set X) (hE : E = ⋂ i, (U i : Set X))
    (x : subsetLocallyRingedSpace X.toLocallyRingedSpace E) :
    IsIso ((subsetLocallyRingedSpace X.toLocallyRingedSpace E).toΓSpec.stalkMap x) := by
  subst hE
  obtain ⟨-, V, -, -, -, -, -, e, he⟩ := exists_iInter_iso_iInter_in_specΓ (X := X) U hU
  have hL : IsIso (e.hom.toHom.stalkMap x) := inferInstance
  have hR := isIso_ofSubset_stalkMap _ _ (e.hom.base x)
  exact isIso_stalkMap_of_eq he x (by
    rw [PresheafedSpace.stalkMap.comp]
    exact @IsIso.comp_isIso _ _ _ _ _ _ _ hR hL)

/-- For an intersection `E` of a nonempty family of quasi-compact opens of an ind-quasi-affine
scheme, the canonical map from `E` to the spectrum of the functions on `E` is injective. -/
lemma injective_toΓSpec_base_subsetLocallyRingedSpace (X : Scheme.{u}) [IsIndQuasiAffine X]
    {I : Type v} [Nonempty I] (U : I → X.Opens) (hU : ∀ i, IsCompact (U i : Set X))
    (E : Set X) (hE : E = ⋂ i, (U i : Set X)) :
    Function.Injective
      (subsetLocallyRingedSpace X.toLocallyRingedSpace E).toΓSpec.base.hom := by
  subst hE
  obtain ⟨-, V, -, -, -, -, -, e, he⟩ := exists_iInter_iso_iInter_in_specΓ (X := X) U hU
  have hbase0 := congrArg (fun q : PresheafedSpace.Hom _ _ ↦ q.base) he
  have hb : ∀ z, (subsetLocallyRingedSpace X.toLocallyRingedSpace
      (⋂ i, (U i : Set X))).toΓSpec.base z = (e.hom.base z).1 := fun z ↦
    (congrArg (fun t : TopCat.Hom _ _ ↦ t.hom z) hbase0).symm
  intro a b hab
  have h := LocallyRingedSpace.iso_hom_base_inv_base_apply e
  exact ((h a).symm.trans (congrArg (fun z ↦ e.inv.base z)
    (Subtype.ext ((hb a).symm.trans (hab.trans (hb b)))))).trans (h b)

/-- The morphism of restrictions to subsets induced by an open immersion is an isomorphism on
stalks. -/
lemma isIso_stalkMap_subsetLocallyRingedSpaceMap {X Y : Scheme.{u}} (g : X ⟶ Y)
    [IsOpenImmersion g] (E : Set Y) (E' : Set X) (h : E' ⊆ g.base ⁻¹' E) (x : E') :
    IsIso ((subsetLocallyRingedSpaceMap g E E' h).stalkMap x) := by
  have h1 := isIso_ofSubset_stalkMap Y.toLocallyRingedSpace E
    ((subsetPresheafedSpaceMap g E E' h).base x)
  have h2 : IsIso (g.toLRSHom.toHom.stalkMap x.1) := inferInstance
  have h3 := isIso_ofSubset_stalkMap X.toLocallyRingedSpace E' x
  have hrhs : IsIso (g.toLRSHom.toHom.stalkMap x.1 ≫
      (ofSubset X.toLocallyRingedSpace E').stalkMap x) :=
    @IsIso.comp_isIso _ _ _ _ _ _ _ h2 h3
  rw [← stalkMap_subsetPresheafedSpaceMap g E E' h x] at hrhs
  exact @IsIso.of_isIso_comp_left _ _ _ _ _ _ _ h1 hrhs

/-! ### The canonical map as a morphism of schemes -/

/-- The restriction of a locally ringed space to the whole space is the space. -/
def ofSubsetUnivIso (X : LocallyRingedSpace.{u}) :
    subsetLocallyRingedSpace X (Set.univ : Set X) ≅ X :=
  @asIso _ _ _ _ (ofSubsetHom X (Set.univ : Set X)) (isIso_ofSubsetHom_univ X)

/-- The image of a morphism of schemes lies in its target. -/
lemma univ_subset_preimage_univ {T' T : Scheme.{u}} (a : T' ⟶ T) :
    (Set.univ : Set T') ⊆ a.base ⁻¹' (Set.univ : Set T) := Set.subset_preimage_univ

/-- If the image of `m` lies in `E'` and `q` maps `E'` into `E`, then the image of `m ≫ q` lies in
`E`. -/
lemma univ_subset_preimage_comp {T Z Y : Scheme.{u}} (m : T ⟶ Z) (q : Z ⟶ Y) {E : Set Y}
    {E' : Set Z} (h : E' ⊆ q.base ⁻¹' E) (hm : (Set.univ : Set T) ⊆ m.base ⁻¹' E') :
    (Set.univ : Set T) ⊆ (m ≫ q).base ⁻¹' E := by
  intro x _
  have hx : (m ≫ q).base x = q.base (m.base x) := by rw [Scheme.Hom.comp_apply]
  rw [Set.mem_preimage, hx]
  exact h (hm (Set.mem_univ x))

/-- The canonical morphism from a scheme to the spectrum of the functions on its underlying set. -/
def univΓSpecMap (T : Scheme.{u}) : T ⟶ Spec (T.sectionsRingOnSubset (Set.univ : Set T)) :=
  ⟨(ofSubsetUnivIso T.toLocallyRingedSpace).inv ≫
    (subsetLocallyRingedSpace T.toLocallyRingedSpace (Set.univ : Set T)).toΓSpec⟩

/-- For a morphism `m : T ⟶ Y` with image in `E ⊆ Y`, the composite of `m` with the canonical map
from `E` to the spectrum of the functions on `E`. -/
def subsetΓSpecLift {T Y : Scheme.{u}} (m : T ⟶ Y) (E : Set Y)
    (hm : (Set.univ : Set T) ⊆ m.base ⁻¹' E) : T ⟶ Spec (Y.sectionsRingOnSubset E) :=
  ⟨(ofSubsetUnivIso T.toLocallyRingedSpace).inv ≫
    subsetLocallyRingedSpaceMap m E (Set.univ : Set T) hm ≫
    (subsetLocallyRingedSpace Y.toLocallyRingedSpace E).toΓSpec⟩

/-- Equal morphisms define equal morphisms `subsetΓSpecLift`. -/
lemma subsetΓSpecLift_congr {T Y : Scheme.{u}} {m m' : T ⟶ Y} (e : m = m') (E : Set Y)
    (hm : (Set.univ : Set T) ⊆ m.base ⁻¹' E) (hm' : (Set.univ : Set T) ⊆ m'.base ⁻¹' E) :
    subsetΓSpecLift m E hm = subsetΓSpecLift m' E hm' := by
  subst e
  rfl

/-- The morphism `subsetΓSpecLift m E hm` is `univΓSpecMap T` followed by the spectrum of the map on
functions induced by `m`. -/
lemma subsetΓSpecLift_eq {T Y : Scheme.{u}} (m : T ⟶ Y) (E : Set Y)
    (hm : (Set.univ : Set T) ⊆ m.base ⁻¹' E) :
    subsetΓSpecLift m E hm = univΓSpecMap T ≫
      Spec.map (Scheme.sectionsRingOnSubsetMap m E (Set.univ : Set T) hm) := by
  refine Scheme.Hom.ext' ?_
  rw [Scheme.Hom.comp_toLRSHom]
  change (ofSubsetUnivIso T.toLocallyRingedSpace).inv ≫
      subsetLocallyRingedSpaceMap m E (Set.univ : Set T) hm ≫
        (subsetLocallyRingedSpace Y.toLocallyRingedSpace E).toΓSpec =
    ((ofSubsetUnivIso T.toLocallyRingedSpace).inv ≫
      (subsetLocallyRingedSpace T.toLocallyRingedSpace (Set.univ : Set T)).toΓSpec) ≫
        Spec.locallyRingedSpaceMap (Scheme.sectionsRingOnSubsetMap m E (Set.univ : Set T) hm)
  exact (congrArg (_ ≫ ·) (subsetLocallyRingedSpaceMap_comp_toΓSpec m E Set.univ hm)).trans
    (Category.assoc _ _ _).symm

/-- The morphism `univΓSpecMap T` followed by the spectrum of the restriction of global functions is
`T.toSpecΓ`. -/
lemma univΓSpecMap_comp_specMap_topToSubset (T : Scheme.{u}) :
    univΓSpecMap T ≫ Spec.map (T.topToSubset (Set.univ : Set T)) = T.toSpecΓ := by
  refine Scheme.Hom.ext' ?_
  rw [Scheme.Hom.comp_toLRSHom]
  change ((ofSubsetUnivIso T.toLocallyRingedSpace).inv ≫
      (subsetLocallyRingedSpace T.toLocallyRingedSpace (Set.univ : Set T)).toΓSpec) ≫
        Spec.locallyRingedSpaceMap (T.topToSubset (Set.univ : Set T)) = T.toSpecΓ.toLRSHom
  have hnat : ofSubsetHom T.toLocallyRingedSpace (Set.univ : Set T) ≫ T.toSpecΓ.toLRSHom =
      (subsetLocallyRingedSpace T.toLocallyRingedSpace (Set.univ : Set T)).toΓSpec ≫
        Spec.locallyRingedSpaceMap (T.topToSubset (Set.univ : Set T)) := by
    rw [← Γ_map_ofSubsetHom T (Set.univ : Set T)]
    exact identityToΓSpec.naturality _
  rw [Category.assoc, ← hnat]
  exact (ofSubsetUnivIso T.toLocallyRingedSpace).inv_hom_id_assoc _

/-- The morphism `univΓSpecMap` is natural in the scheme. -/
lemma comp_univΓSpecMap {T' T : Scheme.{u}} (a : T' ⟶ T) :
    a ≫ univΓSpecMap T = univΓSpecMap T' ≫
      Spec.map (Scheme.sectionsRingOnSubsetMap a (Set.univ : Set T) (Set.univ : Set T')
        (univ_subset_preimage_univ a)) := by
  refine Scheme.Hom.ext' ?_
  rw [Scheme.Hom.comp_toLRSHom, Scheme.Hom.comp_toLRSHom]
  change a.toLRSHom ≫ (ofSubsetUnivIso T.toLocallyRingedSpace).inv ≫
      (subsetLocallyRingedSpace T.toLocallyRingedSpace (Set.univ : Set T)).toΓSpec =
    ((ofSubsetUnivIso T'.toLocallyRingedSpace).inv ≫
      (subsetLocallyRingedSpace T'.toLocallyRingedSpace (Set.univ : Set T')).toΓSpec) ≫
        Spec.locallyRingedSpaceMap (Scheme.sectionsRingOnSubsetMap a (Set.univ : Set T)
          (Set.univ : Set T') (univ_subset_preimage_univ a))
  have hsq : subsetLocallyRingedSpaceMap a (Set.univ : Set T) (Set.univ : Set T')
        (univ_subset_preimage_univ a) ≫ (ofSubsetUnivIso T.toLocallyRingedSpace).hom =
      (ofSubsetUnivIso T'.toLocallyRingedSpace).hom ≫ a.toLRSHom :=
    LocallyRingedSpace.Hom.ext'
      (subsetPresheafedSpaceMap_comp_ofSubset a (Set.univ : Set T) (Set.univ : Set T')
        (univ_subset_preimage_univ a))
  rw [Category.assoc, ← subsetLocallyRingedSpaceMap_comp_toΓSpec a (Set.univ : Set T)
    (Set.univ : Set T') (univ_subset_preimage_univ a), (Iso.eq_comp_inv _).mpr hsq]
  simp only [Category.assoc]
  exact ((ofSubsetUnivIso T'.toLocallyRingedSpace).inv_hom_id_assoc _).symm

/-- The morphism `subsetΓSpecLift m E'` followed by the spectrum of the map on functions induced by
`q` is `subsetΓSpecLift (m ≫ q) E`. -/
@[reassoc]
lemma subsetΓSpecLift_comp_specMap_sectionsRingOnSubsetMap {T Z Y : Scheme.{u}} (m : T ⟶ Z)
    (q : Z ⟶ Y) (E : Set Y) (E' : Set Z) (h : E' ⊆ q.base ⁻¹' E)
    (hm : (Set.univ : Set T) ⊆ m.base ⁻¹' E') :
    subsetΓSpecLift m E' hm ≫ Spec.map (Scheme.sectionsRingOnSubsetMap q E E' h) =
      subsetΓSpecLift (m ≫ q) E (univ_subset_preimage_comp m q h hm) := by
  rw [subsetΓSpecLift_eq, subsetΓSpecLift_eq, Category.assoc, ← Spec.map_comp,
    Scheme.sectionsRingOnSubsetMap_comp]

/-- The morphism `subsetΓSpecLift` is natural in the source. -/
lemma comp_subsetΓSpecLift {T' T Y : Scheme.{u}} (a : T' ⟶ T) (m : T ⟶ Y) (E : Set Y)
    (hm : (Set.univ : Set T) ⊆ m.base ⁻¹' E) :
    a ≫ subsetΓSpecLift m E hm =
      subsetΓSpecLift (a ≫ m) E
        (univ_subset_preimage_comp a m hm (univ_subset_preimage_univ a)) := by
  rw [subsetΓSpecLift_eq, subsetΓSpecLift_eq, ← Category.assoc, comp_univΓSpecMap,
    Category.assoc, ← Spec.map_comp, Scheme.sectionsRingOnSubsetMap_comp]

/-- The version of `comp_subsetΓSpecLift` with an arbitrary proof that the image of the composite
lies in `E`. -/
lemma subsetΓSpecLift_comp_left {T' T Y : Scheme.{u}} (a : T' ⟶ T) (m : T ⟶ Y) (E : Set Y)
    (hm : (Set.univ : Set T) ⊆ m.base ⁻¹' E)
    (hm' : (Set.univ : Set T') ⊆ (a ≫ m).base ⁻¹' E) :
    subsetΓSpecLift (a ≫ m) E hm' = a ≫ subsetΓSpecLift m E hm :=
  (subsetΓSpecLift_congr rfl E hm' _).trans (comp_subsetΓSpecLift a m E hm).symm

/-- The morphism `subsetΓSpecLift m E hm` followed by the spectrum of the restriction of global
functions is `m ≫ Y.toSpecΓ`. -/
lemma subsetΓSpecLift_comp_specMap_topToSubset {T Y : Scheme.{u}} (m : T ⟶ Y) (E : Set Y)
    (hm : (Set.univ : Set T) ⊆ m.base ⁻¹' E) :
    subsetΓSpecLift m E hm ≫ Spec.map (Y.topToSubset E) = m ≫ Y.toSpecΓ := by
  rw [subsetΓSpecLift_eq, Category.assoc, ← Spec.map_comp,
    Scheme.topToSubset_comp_sectionsRingOnSubsetMap, Spec.map_comp, ← Category.assoc,
    univΓSpecMap_comp_specMap_topToSubset, Scheme.toSpecΓ_naturality]

/-! ### Opens contained in the intersection -/

/-- The image of the inclusion of an open contained in `E` lies in `E`. -/
lemma univ_subset_preimage_opensι {X : Scheme.{u}} (E : Set X) (W : X.Opens)
    (hWE : (W : Set X) ⊆ E) : (Set.univ : Set W.toScheme) ⊆ W.ι.base ⁻¹' E :=
  fun x _ ↦ hWE x.2

/-- On an open `W ⊆ E`, the morphism `subsetΓSpecLift W.ι E` is the restriction of the canonical map
of `E` on points. -/
lemma subsetΓSpecLift_opensι_base {X : Scheme.{u}} (E : Set X) (W : X.Opens)
    (hWE : (W : Set X) ⊆ E) (x : W.toScheme) :
    (subsetΓSpecLift W.ι E (univ_subset_preimage_opensι E W hWE)).base x =
      (subsetLocallyRingedSpace X.toLocallyRingedSpace E).toΓSpec.base ⟨x.1, hWE x.2⟩ := by
  have hcbase : ∀ y, (subsetLocallyRingedSpaceMap W.ι E (Set.univ : Set W.toScheme)
          (univ_subset_preimage_opensι E W hWE) ≫
        (subsetLocallyRingedSpace X.toLocallyRingedSpace E).toΓSpec).base y =
      (subsetLocallyRingedSpace X.toLocallyRingedSpace E).toΓSpec.base
        ⟨y.1.1, hWE y.1.2⟩ := fun _ ↦ rfl
  have hpt : ((ofSubsetUnivIso W.toScheme.toLocallyRingedSpace).inv.base x).1 = x :=
    LocallyRingedSpace.iso_hom_base_inv_base_apply
      (ofSubsetUnivIso W.toScheme.toLocallyRingedSpace).symm x
  have h := hcbase ((ofSubsetUnivIso W.toScheme.toLocallyRingedSpace).inv.base x)
  rwa [hpt] at h

/-- For `W ⊆ E`, the image of `Ω ∩ W` under the canonical map of `E` is that under its restriction
to `W`. -/
private lemma image_restrict_toΓSpec {X : Scheme.{u}} (E : Set X) (W : X.Opens)
    (hWE : (W : Set X) ⊆ E) (Ω : Set X)
    {T : Type u} (k : ↥(Set.univ : Set W.toScheme) → T) (j : E → T)
    (hk : ∀ y, k y = j ⟨y.1.1, hWE y.1.2⟩) :
    k '' {y | y.1.1 ∈ Ω} = j '' {z | z.1 ∈ Ω ∩ (W : Set X)} := by
  ext t
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨⟨y.1.1, hWE y.1.2⟩, ⟨hy, y.1.2⟩, (hk y).symm⟩
  · rintro ⟨z, ⟨hzΩ, hzW⟩, rfl⟩
    exact ⟨⟨⟨z.1, hzW⟩, Set.mem_univ _⟩, hzΩ, hk _⟩

/-- Let `E` be an intersection of a nonempty family of quasi-compact opens of an ind-quasi-affine
scheme `X`, and `W` an open of `X` contained in `E`. The canonical morphism from `W` to the spectrum
of the functions on `E` is an open immersion. -/
theorem isOpenImmersion_subsetΓSpecLift_opensι (X : Scheme.{u}) [IsIndQuasiAffine X]
    {I : Type v} [Nonempty I] (U : I → X.Opens) (hU : ∀ i, IsCompact (U i : Set X))
    (E : Set X) (hE : E = ⋂ i, (U i : Set X)) (W : X.Opens) (hWE : (W : Set X) ⊆ E) :
    IsOpenImmersion (subsetΓSpecLift W.ι E (univ_subset_preimage_opensι E W hWE)) := by
  set hsub := univ_subset_preimage_opensι E W hWE
  set n := subsetLocallyRingedSpaceMap W.ι E (Set.univ : Set W.toScheme) hsub
  set jE := (subsetLocallyRingedSpace X.toLocallyRingedSpace E).toΓSpec
  have hcbase : ∀ y, (n ≫ jE).base y = jE.base ⟨y.1.1, hWE y.1.2⟩ := fun _ ↦ rfl
  have hcstalk (y) : IsIso ((n ≫ jE).stalkMap y) := by
    rw [LocallyRingedSpace.stalkMap_comp]
    exact (isIso_stalkMap_toΓSpec_subsetLocallyRingedSpace X U hU E hE (n.base y)).comp_isIso'
      (isIso_stalkMap_subsetLocallyRingedSpaceMap W.ι E (Set.univ : Set W.toScheme) hsub y)
  have hinjc : Function.Injective (n ≫ jE).base.hom := by
    intro a b hab
    rw [hcbase a, hcbase b] at hab
    have h₁ := congrArg Subtype.val
      (injective_toΓSpec_base_subsetLocallyRingedSpace X U hU E hE hab)
    exact Subtype.ext (Subtype.ext h₁)
  have hopenc : IsOpenMap (n ≫ jE).base.hom := by
    intro A hA
    obtain ⟨B, hB, hAB⟩ := isOpen_induced_iff.mp hA
    obtain ⟨Ω, hΩ, hBΩ⟩ := isOpen_induced_iff.mp hB
    have hA' : A = {y | y.1.1 ∈ Ω} := by rw [← hAB, ← hBΩ]; rfl
    rw [hA']
    refine (image_restrict_toΓSpec E W hWE Ω _ jE.base hcbase).symm ▸ ?_
    exact isOpen_image_toΓSpec_of_isOpen X U hU E (Ω ∩ (W : Set X)) hE
      (fun _ hx ↦ hWE hx.2) (hΩ.inter W.2)
  have hoic : LocallyRingedSpace.IsOpenImmersion (n ≫ jE) :=
    LocallyRingedSpace.IsOpenImmersion.of_stalk_iso _
      (Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap
        (n ≫ jE).base.hom.continuous hinjc hopenc)
  exact LocallyRingedSpace.IsOpenImmersion.comp
    ((ofSubsetUnivIso W.toScheme.toLocallyRingedSpace).inv) (n ≫ jE)

/-- The image of the canonical morphism from an open `W ⊆ E` to the spectrum of the functions on `E`
is the image of `W` under the canonical map of `E`. -/
theorem range_subsetΓSpecLift_opensι {X : Scheme.{u}} (E : Set X) (W : X.Opens)
    (hWE : (W : Set X) ⊆ E) :
    Set.range (subsetΓSpecLift W.ι E (univ_subset_preimage_opensι E W hWE)).base =
      subsetΓSpecImage X E (W : Set X) := by
  have hpt := subsetΓSpecLift_opensι_base E W hWE
  ext t
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨⟨x.1, hWE x.2⟩, x.2, (hpt x).symm⟩
  · rintro ⟨z, hz, rfl⟩
    exact ⟨⟨z.1, hz⟩, hpt _⟩

end AlgebraicGeometry

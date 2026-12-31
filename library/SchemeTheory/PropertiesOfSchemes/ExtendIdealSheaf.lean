/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Properties/ExtendIdealSheaf.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs, and revised to its conventions.
-/
module

public import Mathlib.AlgebraicGeometry.IdealSheaf.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.Affine
public import Mathlib.RingTheory.Localization.Finiteness

/-!
# Gluing quasi-coherent ideal sheaves on a finite affine cover

An ideal of the sections over an affine open `V` of a quasi-separated scheme has a largest extension
to a quasi-coherent ideal sheaf. The infimum of the extensions of a finite compatible family glues
the family. It follows that a quasi-coherent ideal sheaf on a quasi-compact and quasi-separated
scheme is the supremum of those of finite type.

## Main definitions

* `DCAG.IdealSheaf.extendAffineIdeal`: the largest quasi-coherent ideal sheaf whose ideal on `V` is
  contained in a given one.
* `DCAG.IdealSheaf.IsCompatibleOnAffineOpens`: compatible families of ideals on affine opens.
* `DCAG.IdealSheaf.glueAffineIdeals`: the ideal sheaf glued from a finite family.

## Main results

* `DCAG.IdealSheaf.ideal_extendAffineIdeal_of_le` and `DCAG.IdealSheaf.ideal_glueAffineIdeals`: the
  ideals of the extension and of the glued ideal sheaf.
* `DCAG.IdealSheaf.exists_fg_le_of_mem`: a section of a quasi-coherent ideal sheaf `K` over an
  affine open lies in a quasi-coherent ideal sheaf of finite type contained in `K` ([Stacks, Tag
  01PF]).
* `DCAG.IdealSheaf.le_iSup_fg`: `K` is the supremum of the quasi-coherent ideal sheaves of finite
  type contained in it ([Stacks, Tag 01PG]).

## References

* [Stacks Project, Tag 01PE](https://stacks.math.columbia.edu/tag/01PE)
* [Stacks Project, Tag 01PF](https://stacks.math.columbia.edu/tag/01PF)
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme
open AlgebraicGeometry.Scheme.IdealSheafData TopologicalSpace

universe u

namespace DCAG.IdealSheaf

/-- Restriction along an inclusion of equal opens is the transport along the equality. -/
theorem map_homOfLE_of_eq {Y : Scheme.{u}} {A B : Y.Opens} (h : A ≤ B) (e : B = A) :
    Y.presheaf.map (homOfLE h).op = eqToHom (by rw [e]) := by
  subst e
  simp

/-- The maps `f.appLE U W` and `f.app U` have the same kernel if `W` is the preimage of `U`. -/
theorem ker_appLE_eq_ker_app {Y Z : Scheme.{u}} (f : Y ⟶ Z) (U : Z.Opens) {W : Y.Opens}
    (e : f ⁻¹ᵁ U = W) :
    RingHom.ker (f.appLE U W (e ▸ le_rfl)).hom = RingHom.ker (f.app U).hom := by
  subst e
  rw [Scheme.Hom.appLE_eq_app]

variable {X : Scheme.{u}} {V : X.Opens}

section Ker

variable (hV : IsAffineOpen V) {S : CommRingCat.{u}} (φ : Γ(X, V) ⟶ S)

/-- The preimage of an affine open `V` under a morphism `Spec S ⟶ V ⟶ X` is everything. -/
theorem preimage_eq_top : (Spec.map φ ≫ hV.fromSpec) ⁻¹ᵁ V = ⊤ := by
  simp [hV.fromSpec_preimage_self]

/-- The morphism `Spec S ⟶ V ⟶ X` given by `φ : Γ(X, V) ⟶ S` is `φ` on sections over `V`. -/
theorem appLE_top : (Spec.map φ ≫ hV.fromSpec).appLE V ⊤ (by rw [preimage_eq_top]) =
    φ ≫ (Scheme.ΓSpecIso _).inv := by
  rw [← Scheme.Hom.appLE_comp_appLE (Spec.map φ)
      hV.fromSpec V ⊤ ⊤ (by rw [hV.fromSpec_preimage_self]) (by simp)]
  dsimp only [Scheme.Hom.appLE]
  rw [hV.fromSpec_app_self, map_homOfLE_of_eq _ hV.fromSpec_preimage_self]
  simp only [Category.assoc, Opens.map_top, eqToHom_op, eqToHom_map, eqToHom_trans,
    eqToHom_refl, Category.id_comp, homOfLE_refl, op_id]
  exact (Scheme.ΓSpecIso_inv_naturality φ).symm

variable [QuasiSeparatedSpace X]

/-- The ideal on `V` of the kernel of the morphism `Spec S ⟶ V ⟶ X` given by `φ` is the kernel of
`φ`. -/
theorem ideal_ker_self : (Spec.map φ ≫ hV.fromSpec).ker.ideal ⟨V, hV⟩ = RingHom.ker φ.hom := by
  rw [Scheme.Hom.ker_apply, ← ker_appLE_eq_ker_app _ V (preimage_eq_top hV φ), appLE_top,
    CommRingCat.hom_comp]
  exact RingHom.ker_equiv_comp _ (Scheme.ΓSpecIso S).symm.commRingCatIsoToRingEquiv

/-- A section over an affine open `W` lies in the kernel of a morphism `Spec S ⟶ V ⟶ X` if its
restrictions to the basic opens of `W` contained in `V` do. -/
theorem mem_ideal_ker_of_locally {W : X.Opens} (hW : IsAffineOpen W) (s : Γ(X, W))
    (h : ∀ r : Γ(X, W), X.basicOpen r ≤ V →
      X.presheaf.map (homOfLE (X.basicOpen_le r)).op s ∈
        (Spec.map φ ≫ hV.fromSpec).ker.ideal ⟨X.basicOpen r, hW.basicOpen r⟩) :
    s ∈ (Spec.map φ ≫ hV.fromSpec).ker.ideal ⟨W, hW⟩ := by
  set g := Spec.map φ ≫ hV.fromSpec with hg
  have hrange : Set.range g.base ⊆ (V : Set X) := by
    rw [hg, Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp, ← hV.range_fromSpec]
    exact Set.image_subset_range _ _
  rw [Scheme.Hom.ker_apply, RingHom.mem_ker]
  refine (Spec S).IsSheaf.section_ext (U := Opposite.op (g ⁻¹ᵁ W)) fun p hp ↦ ?_
  obtain ⟨r, hrle, hpr⟩ :=
    hW.exists_basicOpen_le (V := W ⊓ V) ⟨g.base p, ⟨hp, hrange ⟨p, rfl⟩⟩⟩ hp
  refine ⟨g ⁻¹ᵁ X.basicOpen r, fun x hx ↦ le_trans hrle inf_le_left hx, hpr, ?_⟩
  have hs := h r (hrle.trans inf_le_right)
  rw [Scheme.Hom.ker_apply, RingHom.mem_ker] at hs
  have key : g.app W ≫ (Spec S).presheaf.map
        (homOfLE (((Opens.map g.base).map (homOfLE (X.basicOpen_le r))).le)).op =
      X.presheaf.map (homOfLE (X.basicOpen_le r)).op ≫ g.app (X.basicOpen r) := by
    rw [← Scheme.Hom.appLE_eq_app (f := g) (U := X.basicOpen r), Scheme.Hom.map_appLE,
      Scheme.Hom.appLE]
  rwa [map_zero, ← ConcreteCategory.comp_apply, key, ConcreteCategory.comp_apply]

end Ker

section Extend

variable [QuasiSeparatedSpace X]

/-- The largest quasi-coherent ideal sheaf on `X` whose ideal on the affine open `V` is contained in
`I`: the kernel of `Spec (Γ(X, V) ⧸ I) ⟶ X`. -/
noncomputable def extendAffineIdeal (hV : IsAffineOpen V) (I : Ideal Γ(X, V)) :
    X.IdealSheafData :=
  (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)) ≫ hV.fromSpec).ker

/-- The ideal of `extendAffineIdeal hV I` on `V` is `I`. -/
theorem ideal_extendAffineIdeal_self (hV : IsAffineOpen V) (I : Ideal Γ(X, V)) :
    (extendAffineIdeal hV I).ideal ⟨V, hV⟩ = I := by
  rw [extendAffineIdeal, ideal_ker_self hV (CommRingCat.ofHom (Ideal.Quotient.mk I))]
  exact Ideal.mk_ker

/-- The ideal of `extendAffineIdeal hV I` on an affine open contained in `V` is the restriction of
`I`. -/
theorem ideal_extendAffineIdeal_of_le (hV : IsAffineOpen V) (I : Ideal Γ(X, V)) {W : X.Opens}
    (hW : IsAffineOpen W) (h : W ≤ V) :
    (extendAffineIdeal hV I).ideal ⟨W, hW⟩ = I.map (X.presheaf.map (homOfLE h).op).hom := by
  exact ((extendAffineIdeal hV I).map_ideal (U := ⟨W, hW⟩) (V := ⟨V, hV⟩) h).symm.trans
    (congrArg _ (ideal_extendAffineIdeal_self hV I))

/-- A section over an affine open `W` lies in `extendAffineIdeal hV I` if its restrictions to the
basic opens of `W` contained in `V` do. -/
theorem mem_ideal_extendAffineIdeal_of_locally (hV : IsAffineOpen V) (I : Ideal Γ(X, V))
    {W : X.Opens} (hW : IsAffineOpen W) (s : Γ(X, W))
    (h : ∀ r : Γ(X, W), X.basicOpen r ≤ V →
      X.presheaf.map (homOfLE (X.basicOpen_le r)).op s ∈
        (extendAffineIdeal hV I).ideal ⟨X.basicOpen r, hW.basicOpen r⟩) :
    s ∈ (extendAffineIdeal hV I).ideal ⟨W, hW⟩ :=
  mem_ideal_ker_of_locally hV _ hW s h

end Extend

/-- An ideal of the sections over an affine open is finitely generated if its restrictions to the
members of a cover by basic opens are ([Stacks, Tag 00EO]). -/
theorem fg_of_fg_basicOpen {W : X.Opens} (hW : IsAffineOpen W) (J : Ideal Γ(X, W))
    (t : Set Γ(X, W)) (ht : Ideal.span t = ⊤)
    (h : ∀ r : t, (J.map (X.presheaf.map (homOfLE (X.basicOpen_le r.1)).op).hom).FG) : J.FG := by
  refine Ideal.fg_of_localizationSpan t ht fun g ↦ ?_
  have hloc := hW.isLocalization_basicOpen g.1
  let e : Localization.Away g.1 ≃ₐ[Γ(X, W)] Γ(X, X.basicOpen g.1) :=
    IsLocalization.algEquiv (Submonoid.powers g.1) _ _
  have he : J.map (algebraMap Γ(X, W) (Localization.Away g.1)) =
      (J.map (algebraMap Γ(X, W) Γ(X, X.basicOpen g.1))).map (e.symm : _ →+* _) := by
    rw [Ideal.map_map]
    congr 1
    exact e.symm.toAlgHom.comp_algebraMap.symm
  rw [he]
  exact (h g).map _

/-- An ideal of the sections over an affine open is contained in another if this holds on the
members of a cover by basic opens. -/
theorem le_of_le_basicOpen {W : X.Opens} (hW : IsAffineOpen W) {J J' : Ideal Γ(X, W)}
    (t : Set Γ(X, W)) (ht : Ideal.span t = ⊤)
    (h : ∀ r : t, J.map (X.presheaf.map (homOfLE (X.basicOpen_le r.1)).op).hom ≤
      J'.map (X.presheaf.map (homOfLE (X.basicOpen_le r.1)).op).hom) : J ≤ J' := by
  have := hW.isLocalization_basicOpen
  refine Submodule.le_of_isLocalized_span _ ht (fun r ↦ Γ(X, X.basicOpen r.1))
    (fun r ↦ Algebra.linearMap Γ(X, W) Γ(X, X.basicOpen r.1)) fun r ↦ ?_
  simp only [← Submodule.restrictScalars_localized' Γ(X, X.basicOpen r.1),
    Ideal.localized'_eq_map, RingHom.algebraMap_toAlgebra]
  exact h r

/-- The ideals of a quasi-coherent ideal sheaf on two affine opens have the same restriction to an
affine open contained in both. -/
private theorem map_ideal_eq_map_ideal {X : Scheme.{u}} (K : X.IdealSheafData) {A B C : X.Opens}
    (hA : IsAffineOpen A) (hB : IsAffineOpen B) (hC : IsAffineOpen C) (hAB : A ≤ B) (hAC : A ≤ C) :
    (K.ideal ⟨B, hB⟩).map (X.presheaf.map (homOfLE hAB).op).hom =
      (K.ideal ⟨C, hC⟩).map (X.presheaf.map (homOfLE hAC).op).hom :=
  (K.map_ideal (U := ⟨A, hA⟩) (V := ⟨B, hB⟩) hAB).trans
    (K.map_ideal (U := ⟨A, hA⟩) (V := ⟨C, hC⟩) hAC).symm

/-- The ideals of a quasi-coherent ideal sheaf on all affine opens are finitely generated if those
on the members of an affine open cover are ([Stacks, Tag 01PB]). -/
theorem fg_ideal_of_fg_cover {K : X.IdealSheafData} {ι : Type*} {V : ι → X.Opens}
    (hV : ∀ i, IsAffineOpen (V i)) (hcover : ⨆ i, V i = ⊤)
    (hfg : ∀ i, (K.ideal ⟨V i, hV i⟩).FG) (U : X.affineOpens) : (K.ideal U).FG := by
  obtain ⟨W, hW⟩ := U
  have key : ∀ x : W, ∃ r : Γ(X, W), ((x : X) ∈ X.basicOpen r) ∧ ∃ i, X.basicOpen r ≤ V i := by
    intro x
    obtain ⟨i, hi⟩ := Opens.mem_iSup.mp (hcover.ge (Set.mem_univ x.1))
    obtain ⟨r, hrle, hxr⟩ := hW.exists_basicOpen_le (V := W ⊓ V i) ⟨x.1, ⟨x.2, hi⟩⟩ x.2
    exact ⟨r, hxr, i, hrle.trans inf_le_right⟩
  choose r hxr i hri using key
  refine fg_of_fg_basicOpen hW _ (Set.range r) ?_ ?_
  · rw [← hW.self_le_iSup_basicOpen_iff]
    intro x hx
    exact Opens.mem_iSup.mpr ⟨⟨r ⟨x, hx⟩, ⟨x, hx⟩, rfl⟩, hxr ⟨x, hx⟩⟩
  · rintro ⟨_, ⟨x, rfl⟩⟩
    rw [map_ideal_eq_map_ideal K (hW.basicOpen (r x)) hW (hV (i x)) (X.basicOpen_le _) (hri x)]
    exact (hfg _).map _

/-- An ideal is the supremum of the principal ideals generated by its elements. -/
theorem iSup_span_singleton_eq {R : Type*} [CommRing R] (N : Ideal R) :
    ⨆ x : N, Ideal.span {(x : R)} = N :=
  le_antisymm (iSup_le fun x ↦ Ideal.span_le.mpr (by simp))
    fun y hy ↦ le_iSup (fun x : N ↦ Ideal.span {(x : R)}) ⟨y, hy⟩
      (Ideal.mem_span_singleton_self y)

/-- Let the images of an ideal `N` under finitely many ring maps be finitely generated. Then `N`
contains a finitely generated ideal with the same images. -/
theorem exists_fg_le_map_eq {R : Type*} [CommRing R] (N : Ideal R) {ι : Type*} [Finite ι]
    {S : ι → Type*} [∀ i, CommRing (S i)] (f : ∀ i, R →+* S i)
    (h : ∀ i, (N.map (f i)).FG) :
    ∃ J : Ideal R, J ≤ N ∧ J.FG ∧ ∀ i, N.map (f i) ≤ J.map (f i) := by
  classical
  cases nonempty_fintype ι
  have key : ∀ i, ∃ t : Finset N,
      N.map (f i) ≤ (Ideal.span ((t.image Subtype.val : Finset R) : Set R)).map (f i) := by
    intro i
    have hsup : N.map (f i) ≤ ⨆ x : N, (Ideal.span {(x : R)}).map (f i) := by
      rw [← Ideal.map_iSup, iSup_span_singleton_eq]
    obtain ⟨t, ht⟩ := IsCompactElement.exists_finset_of_le_iSup
      ((Submodule.fg_iff_compact _).mp (h i)) (fun x : N ↦ (Ideal.span {(x : R)}).map (f i)) hsup
    refine ⟨t, ht.trans (iSup₂_le fun x hx ↦ Ideal.map_mono (Ideal.span_le.mpr ?_))⟩
    rintro _ rfl
    exact Ideal.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hx))
  choose t ht using key
  refine ⟨Ideal.span ((Finset.univ.biUnion fun i ↦ (t i).image Subtype.val : Finset R) : Set R),
    Ideal.span_le.mpr ?_, Submodule.fg_span (Set.toFinite _), fun i ↦ ?_⟩
  · intro x hx
    simp only [Finset.coe_biUnion, Finset.coe_univ, Set.mem_iUnion, Finset.coe_image] at hx
    obtain ⟨i, -, y, -, rfl⟩ := hx
    exact y.2
  · refine (ht i).trans (Ideal.map_mono (Ideal.span_mono ?_))
    intro x hx
    simp only [Finset.coe_biUnion, Finset.coe_univ, Set.mem_iUnion]
    exact ⟨i, Set.mem_univ _, hx⟩

section Glue

variable {ι : Type*} {V : ι → X.Opens}

/-- A family of ideals on affine opens is compatible if any two members have the same restriction to
every affine open contained in both of their opens. -/
def IsCompatibleOnAffineOpens (V : ι → X.Opens) (I : ∀ i, Ideal Γ(X, V i)) : Prop :=
  ∀ (i j : ι) {W : X.Opens}, IsAffineOpen W → ∀ (hi : W ≤ V i) (hj : W ≤ V j),
    (I i).map (X.presheaf.map (homOfLE hi).op).hom =
      (I j).map (X.presheaf.map (homOfLE hj).op).hom

variable [QuasiSeparatedSpace X]

/-- The quasi-coherent ideal sheaf glued from a finite family of ideals on affine opens: the infimum
of their largest extensions. -/
noncomputable def glueAffineIdeals (hV : ∀ i, IsAffineOpen (V i)) (I : ∀ i, Ideal Γ(X, V i)) :
    X.IdealSheafData :=
  ⨅ i, extendAffineIdeal (hV i) (I i)

variable {hV : ∀ i, IsAffineOpen (V i)} {I : ∀ i, Ideal Γ(X, V i)} [Finite ι]

/-- The ideal of the sheaf glued from a compatible family on an affine open contained in a member of
the family is the restriction of the ideal on that member. -/
theorem ideal_glueAffineIdeals (hc : IsCompatibleOnAffineOpens V I) {W : X.Opens}
    (hW : IsAffineOpen W) (i : ι) (hi : W ≤ V i) :
    (glueAffineIdeals hV I).ideal ⟨W, hW⟩ = (I i).map (X.presheaf.map (homOfLE hi).op).hom := by
  rw [glueAffineIdeals, ideal_iInf, iInf_apply]
  refine le_antisymm
    ((iInf_le _ i).trans_eq (ideal_extendAffineIdeal_of_le (hV i) (I i) hW hi))
    (le_iInf fun j ↦ ?_)
  refine Ideal.map_le_iff_le_comap.mpr fun a ha ↦
    mem_ideal_extendAffineIdeal_of_locally (hV j) (I j) hW _ fun r hr ↦ ?_
  rw [ideal_extendAffineIdeal_of_le (hV j) (I j) (hW.basicOpen r) hr, ← ConcreteCategory.comp_apply,
    ← Functor.map_comp, ← op_comp, homOfLE_comp,
    ← hc i j (hW.basicOpen r) ((X.basicOpen_le r).trans hi) hr]
  exact Ideal.mem_map_of_mem _ ha

/-- The sheaf glued from a compatible family has the given ideals on the members of the family. -/
theorem ideal_glueAffineIdeals_self (hc : IsCompatibleOnAffineOpens V I) (i : ι) :
    (glueAffineIdeals hV I).ideal ⟨V i, hV i⟩ = I i := by
  rw [ideal_glueAffineIdeals hc (hV i) i le_rfl]
  simp

end Glue

section Extension

/-- The ideal of a quasi-coherent ideal sheaf on an affine open contained in another is the
restriction of the ideal on the larger one. -/
theorem ideal_eq_map (K : X.IdealSheafData) {W V : X.Opens} (hW : IsAffineOpen W)
    (hV : IsAffineOpen V) (h : W ≤ V) :
    K.ideal ⟨W, hW⟩ = (K.ideal ⟨V, hV⟩).map (X.presheaf.map (homOfLE h).op).hom :=
  (K.map_ideal (U := ⟨W, hW⟩) (V := ⟨V, hV⟩) h).symm

/-- Restricting an ideal twice is restricting it once. -/
theorem map_restrict_comp {A B C : X.Opens} (hAB : A ≤ B) (hBC : B ≤ C) (I : Ideal Γ(X, C)) :
    (I.map (X.presheaf.map (homOfLE hBC).op).hom).map (X.presheaf.map (homOfLE hAB).op).hom =
      I.map (X.presheaf.map (homOfLE (hAB.trans hBC)).op).hom := by
  rw [Ideal.map_map, ← CommRingCat.hom_comp, ← Functor.map_comp, ← op_comp, homOfLE_comp]

/-- Let `I₁` be an ideal of the sections over an affine open `V₁` whose restrictions to finitely
many basic opens of `V₁` contain the ideals of the quasi-coherent ideal sheaf `J`. Then so does its
restriction to every affine open of `V₁` covered by them. -/
theorem le_map_shrunk {V₁ : X.Opens} (hV₁ : IsAffineOpen V₁) (J : X.IdealSheafData)
    {I₁ : Ideal Γ(X, V₁)} (T : Finset Γ(X, V₁))
    (hmap : ∀ g ∈ T, J.ideal ⟨X.basicOpen g, hV₁.basicOpen g⟩ ≤
        I₁.map (X.presheaf.map (homOfLE (X.basicOpen_le g)).op).hom)
    {W : X.Opens} (hW : IsAffineOpen W) (hWV : W ≤ V₁)
    (hWcover : W ≤ ⨆ g ∈ T, X.basicOpen g) :
    J.ideal ⟨W, hW⟩ ≤ I₁.map (X.presheaf.map (homOfLE hWV).op).hom := by
  classical
  refine le_of_le_basicOpen hW
    ((T.image fun g ↦ X.presheaf.map (homOfLE hWV).op g : Finset Γ(X, W)) : Set Γ(X, W)) ?_ ?_
  · rw [← hW.self_le_iSup_basicOpen_iff]
    intro x hx
    obtain ⟨g, hg⟩ := Opens.mem_iSup.mp (hWcover hx)
    obtain ⟨hgT, hxg⟩ := Opens.mem_iSup.mp hg
    refine Opens.mem_iSup.mpr ⟨⟨_, Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hgT)⟩, ?_⟩
    rw [Scheme.basicOpen_res]
    exact ⟨hx, hxg⟩
  · rintro ⟨r, hr⟩
    obtain ⟨g, hgT, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hr)
    have hAg : X.basicOpen (X.presheaf.map (homOfLE hWV).op g) ≤ X.basicOpen g := by
      rw [Scheme.basicOpen_res]
      exact inf_le_right
    have hA := hW.basicOpen (X.presheaf.map (homOfLE hWV).op g)
    calc (J.ideal ⟨W, hW⟩).map (X.presheaf.map (homOfLE (X.basicOpen_le _)).op).hom
        = (J.ideal ⟨X.basicOpen g, hV₁.basicOpen g⟩).map
            (X.presheaf.map (homOfLE hAg).op).hom :=
          map_ideal_eq_map_ideal J hA hW (hV₁.basicOpen g) _ hAg
      _ ≤ (I₁.map (X.presheaf.map (homOfLE (X.basicOpen_le g)).op).hom).map
            (X.presheaf.map (homOfLE hAg).op).hom := Ideal.map_mono (hmap g hgT)
      _ = (I₁.map (X.presheaf.map (homOfLE hWV).op).hom).map
            (X.presheaf.map (homOfLE (X.basicOpen_le _)).op).hom := by
          rw [map_restrict_comp, map_restrict_comp]

/-- On a quasi-separated scheme, the intersection of an affine open `V` with a finite union of
affine opens `W i` is covered by finitely many basic opens of `V`, each contained in some `V ⊓ W i`.
-/
theorem exists_finite_basicOpen_cover_inter [QuasiSeparatedSpace X] {V : X.Opens}
    (hV : IsAffineOpen V) {ι : Type*} {W : ι → X.Opens} (hW : ∀ i, IsAffineOpen (W i))
    [Finite ι] :
    ∃ T : Finset Γ(X, V), (∀ g ∈ T, ∃ i, X.basicOpen g ≤ V ⊓ W i) ∧
      V ⊓ (⨆ i, W i) ≤ ⨆ g ∈ T, X.basicOpen g := by
  classical
  have hcpt : IsCompact ((V ⊓ ⨆ i, W i : X.Opens) : Set X) := by
    rw [show ((V ⊓ ⨆ i, W i : X.Opens) : Set X) = ⋃ i, ((V : Set X) ∩ (W i : Set X)) by
      simp [Set.inter_iUnion]]
    exact isCompact_iUnion fun i ↦
      quasiSeparatedSpace_iff_forall_affineOpens.mp ‹_› ⟨V, hV⟩ ⟨W i, hW i⟩
  have hsub : ((V ⊓ ⨆ i, W i : X.Opens) : Set X) ⊆
      ⋃ g : {g : Γ(X, V) // ∃ i, X.basicOpen g ≤ V ⊓ W i},
        ((X.basicOpen g.1 : X.Opens) : Set X) := by
    rintro x ⟨hxV, hxW⟩
    obtain ⟨i, hi⟩ := Opens.mem_iSup.mp hxW
    obtain ⟨g, hgle, hxg⟩ := hV.exists_basicOpen_le (V := V ⊓ W i) ⟨x, ⟨hxV, hi⟩⟩ hxV
    exact Set.mem_iUnion.mpr ⟨⟨g, i, hgle⟩, hxg⟩
  obtain ⟨T, hT⟩ := hcpt.elim_finite_subcover
    (fun g : {g : Γ(X, V) // ∃ i, X.basicOpen g ≤ V ⊓ W i} ↦ ((X.basicOpen g.1 : X.Opens) : Set X))
    (fun g ↦ (X.basicOpen g.1).isOpen) hsub
  refine ⟨T.image Subtype.val, fun g hg ↦ ?_, fun x hx ↦ ?_⟩
  · obtain ⟨y, -, rfl⟩ := Finset.mem_image.mp hg
    exact y.2
  · obtain ⟨g, hg, hxg⟩ := Set.mem_iUnion₂.mp (hT hx)
    exact Opens.mem_iSup.mpr ⟨g.1, Opens.mem_iSup.mpr ⟨Finset.mem_image_of_mem _ hg, hxg⟩⟩

/-- A quasi-coherent ideal sheaf whose ideal on an affine open `V₂` is finitely generated has a
finitely generated ideal on every basic open of an affine open `V₁` contained in `V₂`. -/
theorem fg_map_basicOpen_of_le (J : X.IdealSheafData) {V₁ V₂ : X.Opens} (hV₁ : IsAffineOpen V₁)
    (hV₂ : IsAffineOpen V₂) {g : Γ(X, V₁)} (hg : X.basicOpen g ≤ V₂)
    (hfg : (J.ideal ⟨V₂, hV₂⟩).FG) :
    ((J.ideal ⟨V₁, hV₁⟩).map (X.presheaf.map (homOfLE (X.basicOpen_le g)).op).hom).FG := by
  rw [map_ideal_eq_map_ideal J (hV₁.basicOpen g) hV₁ hV₂ (X.basicOpen_le g) hg]
  exact hfg.map _

/-- Let `J` be a quasi-coherent ideal sheaf and `I₁` an ideal on `V i₁` contained in that of `J`,
with the same restrictions to finitely many basic opens that cover the intersection of `V i₁` with
the `V j`, for `j ∈ s`. Then `I₁` and the ideals of `J` on the `V j` are compatible. -/
theorem isCompatibleOnAffineOpens_of_shrunk {ι : Type*} [DecidableEq ι] {V : ι → X.Opens}
    (hV : ∀ i, IsAffineOpen (V i)) (J : X.IdealSheafData) {s : Finset ι} {i₁ : ι}
    {I₁ : Ideal Γ(X, V i₁)} (hI₁N : I₁ ≤ J.ideal ⟨V i₁, hV i₁⟩) {T : Finset Γ(X, V i₁)}
    (hmapT : ∀ g ∈ T, J.ideal ⟨X.basicOpen g, (hV i₁).basicOpen g⟩ ≤
      I₁.map (X.presheaf.map (homOfLE (X.basicOpen_le g)).op).hom)
    (hT2 : V i₁ ⊓ ⨆ j : {x // x ∈ s}, V j.1 ≤ ⨆ g ∈ T, X.basicOpen g)
    {I : ∀ j, Ideal Γ(X, V j)} (hIi₁ : I i₁ = I₁)
    (hIne : ∀ j, j ≠ i₁ → I j = J.ideal ⟨V j, hV j⟩) :
    IsCompatibleOnAffineOpens (fun j : {x // x ∈ insert i₁ s} ↦ V j.1) (fun j ↦ I j.1) := by
  have key : ∀ (i j : ι), i ∈ insert i₁ s → j ∈ insert i₁ s →
      ∀ {W : X.Opens}, IsAffineOpen W → ∀ (hi : W ≤ V i) (hj : W ≤ V j),
        (I i).map (X.presheaf.map (homOfLE hi).op).hom ≤
          (I j).map (X.presheaf.map (homOfLE hj).op).hom := by
    intro i j hi_mem hj_mem W hW hi hj
    obtain rfl | hji := eq_or_ne j i₁
    · obtain rfl | hij := eq_or_ne i j
      · exact le_rfl
      · rw [hIne i hij, hIi₁, ← ideal_eq_map J hW (hV i) hi]
        exact le_map_shrunk (hV j) J T hmapT hW hj fun x hx ↦ hT2 ⟨hj hx,
          Opens.mem_iSup.mpr ⟨⟨i, Finset.mem_of_mem_insert_of_ne hi_mem hij⟩, hi hx⟩⟩
    · rw [hIne j hji, ← ideal_eq_map J hW (hV j) hj]
      obtain rfl | hij := eq_or_ne i i₁
      · rw [hIi₁]
        exact (Ideal.map_mono hI₁N).trans (ideal_eq_map J hW (hV i) hi).ge
      · rw [hIne i hij, ← ideal_eq_map J hW (hV i) hi]
  intro i j W hW hi hj
  exact le_antisymm (key i.1 j.1 i.2 j.2 hW hi hj) (key j.1 i.1 j.2 i.2 hW hj hi)

/-- Let `J` be a quasi-coherent ideal sheaf whose ideals on the affine opens `V j`, for `j ∈ s`, are
finitely generated. There is a compatible family of ideals on the `V j` and a further `V i₁` that
consists of finitely generated ideals contained in those of `J` and equals `J` on the `V j`. -/
private theorem exists_isCompatibleOnAffineOpens_fg [QuasiSeparatedSpace X]
    {ι : Type*} [DecidableEq ι] {V : ι → X.Opens} (hV : ∀ i, IsAffineOpen (V i))
    (J : X.IdealSheafData) {s : Finset ι} (hfg : ∀ j ∈ s, (J.ideal ⟨V j, hV j⟩).FG) {i₁ : ι}
    (hi₁ : i₁ ∉ s) :
    ∃ I : ∀ j : ι, Ideal Γ(X, V j),
      IsCompatibleOnAffineOpens (fun j : {x // x ∈ insert i₁ s} ↦ V j.1) (fun j ↦ I j.1) ∧
      (∀ j, I j ≤ J.ideal ⟨V j, hV j⟩) ∧ (∀ j ∈ insert i₁ s, (I j).FG) ∧
      ∀ j ∈ s, I j = J.ideal ⟨V j, hV j⟩ := by
  obtain ⟨T, hT1, hT2⟩ := exists_finite_basicOpen_cover_inter (hV i₁)
    (W := fun j : {x // x ∈ s} ↦ V j.1) (fun j ↦ hV j.1)
  obtain ⟨I₁, hI₁, hI₁fg, hI₁map⟩ := exists_fg_le_map_eq (J.ideal ⟨V i₁, hV i₁⟩)
    (f := fun g : {g : Γ(X, V i₁) // g ∈ T} ↦
      (X.presheaf.map (homOfLE (X.basicOpen_le g.1)).op).hom) fun g ↦ by
    obtain ⟨j, hj⟩ := hT1 g.1 g.2
    exact fg_map_basicOpen_of_le J (hV i₁) (hV j.1) (hj.trans inf_le_right) (hfg j.1 j.2)
  let I : ∀ j, Ideal Γ(X, V j) := Function.update (fun j ↦ J.ideal ⟨V j, hV j⟩) i₁ I₁
  have hI : I i₁ = I₁ := Function.update_self _ _ _
  have hI' (j) (hj : j ≠ i₁) : I j = J.ideal ⟨V j, hV j⟩ := Function.update_of_ne hj _ _
  refine ⟨I, isCompatibleOnAffineOpens_of_shrunk hV J hI₁ (fun g hgT ↦ (ideal_eq_map J
    ((hV i₁).basicOpen g) (hV i₁) (X.basicOpen_le g)).le.trans (hI₁map ⟨g, hgT⟩)) hT2 hI hI',
    fun j ↦ ?_, fun j hj ↦ ?_, fun j hj ↦ hI' j fun h ↦ hi₁ (h ▸ hj)⟩
  all_goals obtain rfl | hji := eq_or_ne j i₁
  · exact hI.trans_le hI₁
  · exact (hI' j hji).le
  · rwa [hI]
  · rw [hI' j hji]
    exact hfg j (Finset.mem_of_mem_insert_of_ne hj hji)

/-- Let `J ≤ K` be quasi-coherent ideal sheaves such that the ideals of `J` on the affine opens `V
j`, for `j ∈ s`, are finitely generated. There is a quasi-coherent ideal sheaf contained in `K` with
the same ideals on the `V j` and a finitely generated one on a further `V i₁`. -/
theorem exists_fg_step [QuasiSeparatedSpace X] {K : X.IdealSheafData}
    {ι : Type*} [DecidableEq ι] {V : ι → X.Opens} (hV : ∀ i, IsAffineOpen (V i))
    {J : X.IdealSheafData} (hJK : J ≤ K) {s : Finset ι}
    (hfg : ∀ j ∈ s, (J.ideal ⟨V j, hV j⟩).FG) {i₁ : ι} (hi₁ : i₁ ∉ s) :
    ∃ J' : X.IdealSheafData, J' ≤ K ∧ (∀ j ∈ insert i₁ s, (J'.ideal ⟨V j, hV j⟩).FG) ∧
      ∀ j ∈ s, J'.ideal ⟨V j, hV j⟩ = J.ideal ⟨V j, hV j⟩ := by
  obtain ⟨I, hc, hIJ, hIfg, hI⟩ := exists_isCompatibleOnAffineOpens_fg hV J hfg hi₁
  have h (j) (hj : j ∈ insert i₁ s) :
      (glueAffineIdeals (fun j : {x // x ∈ insert i₁ s} ↦ hV j.1) (fun j ↦ I j.1) ⊓ K).ideal
        ⟨V j, hV j⟩ = I j := by
    rw [ideal_inf, Pi.inf_apply, ideal_glueAffineIdeals_self hc ⟨j, hj⟩]
    exact inf_eq_left.mpr ((hIJ j).trans (hJK _))
  exact ⟨_, inf_le_right, fun j hj ↦ (h j hj).symm ▸ hIfg j hj,
    fun j hj ↦ (h j (Finset.mem_insert_of_mem hj)).trans (hI j hj)⟩

/-- Let `J₀ ≤ K` be quasi-coherent ideal sheaves and `V` a finite affine open cover such that the
ideal of `J₀` on `V i₀` is finitely generated. There is a quasi-coherent ideal sheaf of finite type
contained in `K` with the ideal of `J₀` on `V i₀`. -/
theorem exists_fg_of_cover [QuasiSeparatedSpace X] {K : X.IdealSheafData} {ι : Type*}
    [Finite ι] {V : ι → X.Opens} (hV : ∀ i, IsAffineOpen (V i))
    (hcover : ⨆ i, V i = ⊤) {J₀ : X.IdealSheafData} (hJ₀ : J₀ ≤ K) (i₀ : ι)
    (hfg₀ : (J₀.ideal ⟨V i₀, hV i₀⟩).FG) :
    ∃ J : X.IdealSheafData, J ≤ K ∧ (∀ W : X.affineOpens, (J.ideal W).FG) ∧
      J.ideal ⟨V i₀, hV i₀⟩ = J₀.ideal ⟨V i₀, hV i₀⟩ := by
  classical
  cases nonempty_fintype ι
  have main : ∀ s : Finset ι, ∃ J : X.IdealSheafData, J ≤ K ∧
      (∀ j ∈ insert i₀ s, (J.ideal ⟨V j, hV j⟩).FG) ∧
      J.ideal ⟨V i₀, hV i₀⟩ = J₀.ideal ⟨V i₀, hV i₀⟩ := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨J₀, hJ₀, by simpa using hfg₀, rfl⟩
    | @insert i₁ s hi₁ ih =>
      obtain ⟨J, hJK, hJfg, hJ0⟩ := ih
      by_cases hmem : i₁ ∈ insert i₀ s
      · exact ⟨J, hJK, by rwa [Finset.insert_comm, Finset.insert_eq_self.mpr hmem], hJ0⟩
      · obtain ⟨J', hJ'K, hJ'fg, hJ'eq⟩ := exists_fg_step hV hJK hJfg hmem
        refine ⟨J', hJ'K, by rwa [Finset.insert_comm], ?_⟩
        rw [hJ'eq i₀ (Finset.mem_insert_self _ _), hJ0]
  obtain ⟨J, hJK, hJfg, hJ0⟩ := main Finset.univ
  exact ⟨J, hJK, fg_ideal_of_fg_cover hV hcover
    (fun i ↦ hJfg i (Finset.mem_insert_of_mem (Finset.mem_univ i))), hJ0⟩

/-- On a quasi-compact and quasi-separated scheme, a section of a quasi-coherent ideal sheaf `K`
over an affine open lies in a quasi-coherent ideal sheaf of finite type contained in `K` ([Stacks,
Tag 01PF]). -/
theorem exists_fg_le_of_mem [CompactSpace X] [QuasiSeparatedSpace X] (K : X.IdealSheafData)
    {U : X.Opens} (hU : IsAffineOpen U) {a : Γ(X, U)} (ha : a ∈ K.ideal ⟨U, hU⟩) :
    ∃ J : X.IdealSheafData, J ≤ K ∧ (∀ W : X.affineOpens, (J.ideal W).FG) ∧
      a ∈ J.ideal ⟨U, hU⟩ := by
  classical
  have hcov : (Set.univ : Set X) ⊆ ⋃ W : X.affineOpens, ((W.1 : X.Opens) : Set X) := by
    intro x _
    obtain ⟨_, ⟨W, hW, rfl⟩, hxW, -⟩ :=
      X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
    exact Set.mem_iUnion.mpr ⟨⟨W, hW⟩, hxW⟩
  obtain ⟨t, ht⟩ := (isCompact_univ (X := (X : TopCat))).elim_finite_subcover
    (fun W : X.affineOpens ↦ ((W.1 : X.Opens) : Set X)) (fun W ↦ W.1.2) hcov
  have hfg : ((extendAffineIdeal hU (Ideal.span {a}) ⊓ K).ideal ⟨U, hU⟩).FG := by
    rw [ideal_inf, Pi.inf_apply, ideal_extendAffineIdeal_self,
      inf_eq_left.mpr (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr ha))]
    exact Submodule.fg_span (Set.finite_singleton a)
  obtain ⟨J, hJK, hJfg, hJ0⟩ := exists_fg_of_cover
    (K := K) (ι := Option {W // W ∈ t})
    (V := fun o ↦ o.elim U fun W ↦ (W.1.1 : X.Opens))
    (fun o ↦ by cases o with | none => exact hU | some W => exact W.1.2)
    (by
      refine top_le_iff.mp fun x _ ↦ ?_
      obtain ⟨W, hW, hxW⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ x))
      exact Opens.mem_iSup.mpr ⟨some ⟨W, hW⟩, hxW⟩)
    (J₀ := extendAffineIdeal hU (Ideal.span {a}) ⊓ K) inf_le_right none hfg
  refine ⟨J, hJK, hJfg, ?_⟩
  have hJ0' : J.ideal ⟨U, hU⟩ =
    (extendAffineIdeal hU (Ideal.span {a}) ⊓ K).ideal ⟨U, hU⟩ := hJ0
  rw [hJ0', ideal_inf, Pi.inf_apply, ideal_extendAffineIdeal_self]
  exact ⟨Ideal.mem_span_singleton_self a, ha⟩

/-- On a quasi-compact and quasi-separated scheme, a quasi-coherent ideal sheaf is the supremum of
the quasi-coherent ideal sheaves of finite type contained in it ([Stacks, Tag 01PG]). -/
theorem le_iSup_fg [CompactSpace X] [QuasiSeparatedSpace X] (K : X.IdealSheafData) :
    K ≤ ⨆ J : {J : X.IdealSheafData // (∀ W : X.affineOpens, (J.ideal W).FG) ∧ J ≤ K},
      (J : X.IdealSheafData) := by
  intro W a ha
  obtain ⟨J, hJK, hJfg, haJ⟩ := exists_fg_le_of_mem K W.2 (a := a) ha
  exact le_iSup (fun J : {J : X.IdealSheafData // (∀ W : X.affineOpens, (J.ideal W).FG) ∧ J ≤ K} ↦
    (J : X.IdealSheafData)) ⟨J, hJfg, hJK⟩ W haJ

end Extension

end DCAG.IdealSheaf

/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Groupoids/Slicing/FunctionsOnIntersection.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings, proofs.
-/
module

public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import SchemeTheory.MoreOnGroupoidSchemes.SectionsOnIntersection
public import SchemeTheory.MoreOnMorphisms.IndQuasiAffine
import SchemeTheory.MoreOnGroupoidSchemes.InverseImageStalk

/-!
# Functions on an intersection of quasi-compact opens

## Main definitions

* `AlgebraicGeometry.Scheme.sectionsRingOnSubset`: the ring `Γ(E, 𝒪_X)` of global sections of the
  inverse image of `𝒪_X` on a subset `E`.

## Main results

* `AlgebraicGeometry.colimit_sectionsRing_iso_sectionsRingOnSubset`: `Γ(E, 𝒪_X) = colim Γ(U i, 𝒪_X)`
  for the intersection `E` of a directed family of quasi-compact opens `U i`.
* `AlgebraicGeometry.isOpenImmersion_toSpecΓ_of_isIndQuasiAffine`: a quasi-compact open `U` of an
  ind-quasi-affine scheme is an open subscheme of `Spec Γ(U, 𝒪_X)`.

## References

* [Stacks Project, Tag 0API](https://stacks.math.columbia.edu/tag/0API)
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry
open scoped AlgebraicGeometry

universe u

namespace AlgebraicGeometry

/-- The ring `Γ(E, 𝒪_X)` of global sections of the inverse image of `𝒪_X` on a subset `E`. -/
def Scheme.sectionsRingOnSubset (X : Scheme.{u}) (E : Set X) : CommRingCat.{u} :=
  ((TopCat.Sheaf.pullback CommRingCat.{u} (DCAG.subsetInclusion (TopCat.of X) E)).obj
      X.toSheafedSpace.sheaf).obj.obj (op ⊤)

/-- The diagram of the rings `Γ(U i, 𝒪_X)`. -/
def Scheme.sectionsRingDiagram (X : Scheme.{u}) {I : Type u} (U : I → X.Opens) :
    intersectionIndex U ⥤ CommRingCat.{u} where
  obj i := Γ(X, U i.val)
  map f := X.presheaf.map (homOfLE f.le).op
  map_id _ := X.presheaf.map_id _
  map_comp _ _ := X.presheaf.map_comp _ _

/-- The restriction `Γ(U i, 𝒪_X) ⟶ Γ(E, 𝒪_X)`, for `E ⊆ U i`. -/
def Scheme.stageToSubset (X : Scheme.{u}) {I : Type u} (U : I → X.Opens) (E : Set X)
    (hE : ∀ i, E ⊆ U i) (i : intersectionIndex U) :
    (Scheme.sectionsRingDiagram X U).obj i ⟶ Scheme.sectionsRingOnSubset X E :=
  (((TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat.{u}
      (DCAG.subsetInclusion (TopCat.of X) E)).unit.app
        X.toSheafedSpace.sheaf).hom.app (op (U i.val))) ≫
    ((TopCat.Sheaf.pullback CommRingCat.{u} (DCAG.subsetInclusion (TopCat.of X) E)).obj
      X.toSheafedSpace.sheaf).obj.map
        (homOfLE (by
          intro x hx
          exact hE i.val x.2)).op

/-- An ind-quasi-affine scheme is quasi-separated. -/
instance quasiSeparatedSpace_of_isIndQuasiAffine (X : Scheme.{u})
    [AlgebraicGeometry.IsIndQuasiAffine X] : QuasiSeparatedSpace X := by
  constructor
  intro U V hUopen hUc hVopen hVc
  let W : X.Opens := ⟨U ∪ V, hUopen.union hVopen⟩
  have : W.toScheme.IsQuasiAffine :=
    AlgebraicGeometry.IsIndQuasiAffine.isQuasiAffine W (hUc.union hVc)
  exact (isQuasiSeparated_iff_quasiSeparatedSpace _ W.isOpen).mpr
    (inferInstanceAs (QuasiSeparatedSpace W.toScheme)) U V
    Set.subset_union_left hUopen hUc Set.subset_union_right hVopen hVc

/-- For a quasi-compact open `U` of an ind-quasi-affine scheme, `U ⟶ Spec Γ(U, 𝒪_X)` is an open
immersion. -/
theorem isOpenImmersion_toSpecΓ_of_isIndQuasiAffine (X : Scheme.{u})
    [AlgebraicGeometry.IsIndQuasiAffine X] (U : X.Opens) (hU : IsCompact (U : Set X)) :
    IsOpenImmersion U.toSpecΓ := by
  have : U.toScheme.IsQuasiAffine :=
    AlgebraicGeometry.IsIndQuasiAffine.isQuasiAffine U hU
  unfold Scheme.Opens.toSpecΓ
  infer_instance

/-- The restrictions `Γ(U i, 𝒪_X) ⟶ Γ(E, 𝒪_X)` are compatible. -/
lemma Scheme.sectionsRingDiagram_map_stageToSubset (X : Scheme.{u}) {I : Type u}
    (U : I → X.Opens) (E : Set X) (hE : ∀ i, E ⊆ U i) {i j : intersectionIndex U} (f : i ⟶ j) :
    (Scheme.sectionsRingDiagram X U).map f ≫ Scheme.stageToSubset X U E hE j =
      Scheme.stageToSubset X U E hE i := by
  let u := (TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat.{u}
    (DCAG.subsetInclusion (TopCat.of X) E)).unit.app X.toSheafedSpace.sheaf
  have h := u.hom.naturality (homOfLE f.le).op
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h).trans ?_)
  exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (((TopCat.Sheaf.pullback CommRingCat.{u}
    (DCAG.subsetInclusion (TopCat.of X) E)).obj X.toSheafedSpace.sheaf).obj.map_comp _ _).symm)

/-- The cocone of the restrictions `Γ(U i, 𝒪_X) ⟶ Γ(E, 𝒪_X)`. -/
def Scheme.sectionsRingCocone (X : Scheme.{u}) {I : Type u} (U : I → X.Opens) (E : Set X)
    (hE : ∀ i, E ⊆ U i) : Cocone (Scheme.sectionsRingDiagram X U) where
  pt := Scheme.sectionsRingOnSubset X E
  ι :=
    { app := Scheme.stageToSubset X U E hE
      naturality := fun _ _ f ↦
        (Scheme.sectionsRingDiagram_map_stageToSubset X U E hE f).trans (Category.comp_id _).symm }

/-- `pullbackForgetMap` respects the restrictions `Γ(U i, 𝒪_X) ⟶ Γ(E, 𝒪_X)`. -/
private lemma pullbackForgetMap_stageToSubset (X : Scheme.{u}) {I : Type u} (U : I → X.Opens)
    (E : Set X) (hE : ∀ i, E ⊆ U i) (i : intersectionIndex U) (s : Γ(X, U i.val)) :
    (pullbackForgetMap (DCAG.subsetInclusion (TopCat.of X) E) X.toSheafedSpace.sheaf).hom.app (op ⊤)
        (AlgebraicGeometry.stageToSubset ((sheafForget (Opens.grothendieckTopology X)).obj
          X.toSheafedSpace.sheaf) U E hE i s) = Scheme.stageToSubset X U E hE i s := by
  let g := DCAG.subsetInclusion (TopCat.of X) E
  let a : (⊤ : Opens E) ⟶ (Opens.map g).obj (U i.val) := homOfLE fun x _ ↦ hE i.val x.2
  refine (NatTrans.naturality_apply (pullbackForgetMap g X.toSheafedSpace.sheaf).hom a.op
    _).trans ?_
  exact congrArg _ (pullbackForgetMap_unit g X.toSheafedSpace.sheaf (U i.val) s)

/-- Let `E` be the intersection of a nonempty directed family of quasi-compact opens `U i` of a
quasi-separated scheme. Then `Γ(E, 𝒪_X) = colim Γ(U i, 𝒪_X)`. -/
theorem colimit_sectionsRing_iso_sectionsRingOnSubset (X : Scheme.{u})
    [QuasiSeparatedSpace X] {I : Type u} [Nonempty I] (U : I → X.Opens)
    (hU : ∀ i, IsCompact (U i : Set X))
    (hdir : ∀ i j, ∃ k, (U k : Set X) ⊆ U i ∩ U j)
    (E : Set X) (hE : E = ⋂ i, (U i : Set X)) :
    ∃ e : colimit (Scheme.sectionsRingDiagram X U) ≅ Scheme.sectionsRingOnSubset X E,
      ∀ i, colimit.ι (Scheme.sectionsRingDiagram X U) i ≫ e.hom =
        Scheme.stageToSubset X U E
          (fun j ↦ by rw [hE]; exact Set.iInter_subset _ j) i := by
  have := filtered_intersectionIndex U hdir
  have hE' (i : I) : E ⊆ U i := hE ▸ Set.iInter_subset _ i
  let F := X.toSheafedSpace.sheaf
  let F' := (sheafForget (Opens.grothendieckTopology X)).obj F
  let D := Scheme.sectionsRingDiagram X U
  let φ : colimit D ⟶ Scheme.sectionsRingOnSubset X E :=
    colimit.desc D (Scheme.sectionsRingCocone X U E hE')
  have hφ (i) : colimit.ι D i ≫ φ = Scheme.stageToSubset X U E hE' i := colimit.ι_desc _ i
  obtain ⟨e, he⟩ := colimit_sections_equiv_sections_iInter F' U hU hdir E hE
  let θ := (pullbackForgetMap (DCAG.subsetInclusion (TopCat.of X) E) F).hom.app (op ⊤)
  let c := preservesColimitIso (forget CommRingCat) D
  have hc (x) : φ (c.inv x) = θ (e x) := by
    obtain ⟨i, s, rfl⟩ := Types.jointly_surjective' x
    have h₁ : c.inv (colimit.ι (D ⋙ forget CommRingCat) i s) = colimit.ι D i s :=
      congrArg (fun k ↦ k s) (ι_preservesColimitIso_inv (forget CommRingCat) D i)
    refine (congrArg φ h₁).trans ((congrArg (fun k ↦ k s) (hφ i)).trans ?_)
    exact (pullbackForgetMap_stageToSubset X U E hE' i s).symm.trans (congrArg θ (he i s).symm)
  have hcθ : φ ∘ c.symm.toEquiv = θ ∘ e := funext hc
  have hb : Function.Bijective φ := (Function.Bijective.of_comp_iff φ c.symm.toEquiv.bijective).1
    (hcθ.symm ▸ (bijective_pullbackForgetMap_app _ F ⊤).comp e.bijective)
  have : IsIso φ := (ConcreteCategory.isIso_iff_bijective φ).2 hb
  exact ⟨asIso φ, hφ⟩

/-- Let `E` be the intersection of a nonempty directed family of quasi-compact opens `U i` of a
quasi-separated scheme. Then the restrictions `Γ(U i, 𝒪_X) ⟶ Γ(E, 𝒪_X)` form a colimit cocone. -/
theorem Scheme.nonempty_isColimit_sectionsRingCocone (X : Scheme.{u}) [QuasiSeparatedSpace X]
    {I : Type u} [Nonempty I] (U : I → X.Opens) (hU : ∀ i, IsCompact (U i : Set X))
    (hdir : ∀ i j, ∃ k, (U k : Set X) ⊆ U i ∩ U j) (E : Set X) (hE : E = ⋂ i, (U i : Set X))
    (hE' : ∀ i, E ⊆ U i) : Nonempty (IsColimit (Scheme.sectionsRingCocone X U E hE')) := by
  obtain ⟨e, he⟩ := colimit_sectionsRing_iso_sectionsRingOnSubset X U hU hdir E hE
  exact ⟨(colimit.isColimit _).ofIsoColimit (Cocone.ext e he)⟩

end AlgebraicGeometry

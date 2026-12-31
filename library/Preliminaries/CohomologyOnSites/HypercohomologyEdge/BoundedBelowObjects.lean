/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/HypercohomologyEdge/BoundedBelowObjects.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings and proofs.
-/
module

public import Preliminaries.CohomologyOnSites.HypercohomologyEdge.SingleSheaf
public import Preliminaries.CohomologyOnSites.HypercohomologyEdge.TruncationTowerConstancy

/-!
# The hypercohomology edge morphism at bounded below objects

Let `(C, O)` be a ringed site, `U` an object of `C` and `K` an object of the unbounded derived
category of `O`-modules. If the cohomology sheaves of `K` have no higher cohomology over `U`, then
the edge morphism `H^q(U, τ_{≥ a}K) ⟶ Γ(U, H^q(τ_{≥ a}K))` is an isomorphism for all `a` and `q`.
For `q = a` this holds without a hypothesis on `K`.

## Main results

* `DCAG.Cohomology.HypercohomologyEdge.isIso_hypercohomologyEdge_app_truncGE_self`: the case
  `q = a`.
* `DCAG.Cohomology.HypercohomologyEdge.isIso_hypercohomologyEdge_app_truncGE`: all degrees.

## References

* [Stacks Project, Tag 0BKZ](https://stacks.math.columbia.edu/tag/0BKZ)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open CategoryTheory.Triangulated

namespace DCAG.NatTransSquare

variable {D : Type*} [Category* D] {E : Type*} [Category* E] {F G : D ⥤ E}

/-- Let two functors map `f : X ⟶ Y` to isomorphisms. If a natural transformation between them is an
isomorphism at `Y`, then it is one at `X`. -/
lemma isIso_app_of_isIso_app_cod (α : F ⟶ G) {X Y : D} (f : X ⟶ Y)
    (hF : IsIso (F.map f)) (hG : IsIso (G.map f)) (h : IsIso (α.app Y)) :
    IsIso (α.app X) := by
  have : IsIso (F.map f ≫ α.app Y) := IsIso.comp_isIso' hF h
  rw [α.naturality f] at this
  exact IsIso.of_isIso_comp_right (α.app X) (G.map f)

/-- Let two functors map `f : X ⟶ Y` to isomorphisms. If a natural transformation between them is an
isomorphism at `X`, then it is one at `Y`. -/
lemma isIso_app_of_isIso_app_dom (α : F ⟶ G) {X Y : D} (f : X ⟶ Y)
    (hF : IsIso (F.map f)) (hG : IsIso (G.map f)) (h : IsIso (α.app X)) :
    IsIso (α.app Y) := by
  have : IsIso (α.app X ≫ G.map f) := IsIso.comp_isIso' h hG
  rw [← α.naturality f] at this
  exact IsIso.of_isIso_comp_left (F.map f) (α.app Y)

/-- Let a natural transformation `F ⟶ G` be an isomorphism at `X` and at `Y`. If `G` maps
`f : X ⟶ Y` to an isomorphism, then so does `F`. -/
lemma isIso_map_of_isIso_app (α : F ⟶ G) {X Y : D} (f : X ⟶ Y)
    (hX : IsIso (α.app X)) (hY : IsIso (α.app Y)) (hG : IsIso (G.map f)) :
    IsIso (F.map f) := by
  have : IsIso (F.map f ≫ α.app Y) := by
    rw [α.naturality f]
    exact IsIso.comp_isIso' hX hG
  exact IsIso.of_isIso_comp_right (F.map f) (α.app Y)

end DCAG.NatTransSquare

namespace DCAG.Cohomology.HypercohomologyEdge

universe u v wRing wModule g

attribute [local instance] HasDerivedCategory.standard

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  (O : Sheaf J RingCat.{wRing})
  [HasSheafify J AddCommGrpCat.{wModule}]
  [J.WEqualsLocallyBijective AddCommGrpCat.{wModule}]
  [IsGrothendieckAbelian.{g} (SheafOfModules.{wModule} O)]
  [EnoughInjectives (SheafOfModules.{wModule} O)]

attribute [local instance] evaluation_additive

omit [EnoughInjectives (SheafOfModules.{wModule} O)] in
/-- Let `f : X ⟶ Y` induce isomorphisms on `H^q(U, -)` and on the cohomology sheaves of degree `q`.
Then the edge morphism in degree `q` is an isomorphism at `X` if and only if it is one at `Y`. -/
lemma isIso_hypercohomologyEdge_app_iff_of_isIso_map (U : C) (q : ℤ)
    {X Y : DerivedCategory (SheafOfModules.{wModule} O)} (f : X ⟶ Y)
    (hsec : IsIso ((DerivedCategory.homologyFunctor
      (ModuleCat.{wModule} (O.obj.obj (.op U))) q).map ((derivedSections O U).map f)))
    (hsheaf : IsIso ((DerivedCategory.homologyFunctor (SheafOfModules.{wModule} O) q).map f)) :
    IsIso ((hypercohomologyEdge O U q).app X) ↔
      IsIso ((hypercohomologyEdge O U q).app Y) := by
  have hF : IsIso ((derivedSections O U ⋙ DerivedCategory.homologyFunctor
    (ModuleCat.{wModule} (O.obj.obj (.op U))) q).map f) := hsec
  have hG : IsIso ((DerivedCategory.homologyFunctor (SheafOfModules.{wModule} O) q ⋙
      SheafOfModules.evaluation O (.op U)).map f) :=
    Functor.map_isIso (SheafOfModules.evaluation O (.op U)) _
  exact ⟨DCAG.NatTransSquare.isIso_app_of_isIso_app_dom _ f hF hG,
    DCAG.NatTransSquare.isIso_app_of_isIso_app_cod _ f hF hG⟩

omit [IsGrothendieckAbelian.{g} (SheafOfModules.{wModule} O)]
  [EnoughInjectives (SheafOfModules.{wModule} O)] in
/-- The object `τ_{< a + 1}(τ_{≥ a}K)` has no cohomology in degrees `> a`. -/
lemma isLE_truncLTGE (K : DerivedCategory (SheafOfModules.{wModule} O)) (a : ℤ) :
    DerivedCategory.TStructure.t.IsLE
      ((DerivedCategory.TStructure.t.truncLTGE a (a + 1)).obj K) a := by
  have h : DerivedCategory.TStructure.t.IsLE
    ((DerivedCategory.TStructure.t.truncLTGE a (a + 1)).obj K) (a + 1 - 1) := inferInstance
  simpa using h

/-- The edge morphism in degree `a` is an isomorphism at `τ_{< a + 1}(τ_{≥ a}K)`. -/
lemma isIso_hypercohomologyEdge_app_truncLTGE (U : C)
    (K : DerivedCategory (SheafOfModules.{wModule} O)) (a : ℤ) :
    IsIso ((hypercohomologyEdge O U a).app
      ((DerivedCategory.TStructure.t.truncLTGE a (a + 1)).obj K)) := by
  obtain ⟨e⟩ := DCAG.TruncationLevel.nonempty_iso_singleFunctor_truncLTGE a K
  exact DCAG.NatTransSquare.isIso_app_of_isIso_app_cod (hypercohomologyEdge O U a) e.hom
    (Functor.map_isIso _ _) (Functor.map_isIso _ _)
    (isIso_hypercohomologyEdge_app_single O U _ a)

/-- The edge morphism in a degree `q < a` is an isomorphism at `τ_{≥ a}K`: both sides are zero. -/
lemma isIso_hypercohomologyEdge_app_truncGE_of_lt (U : C)
    (K : DerivedCategory (SheafOfModules.{wModule} O)) (a q : ℤ) (hq : q < a) :
    IsIso ((hypercohomologyEdge O U q).app
      ((DerivedCategory.TStructure.t.truncGE a).obj K)) := by
  have hsrc : IsZero ((DerivedCategory.homologyFunctor
      (ModuleCat.{wModule} (O.obj.obj (.op U))) q).obj
      ((derivedSections O U).obj ((DerivedCategory.TStructure.t.truncGE a).obj K))) :=
    DCAG.DerivedFunctor.isZero_homology_totalRightDerived_obj
      (SheafOfModules.evaluation O (.op U)) _ a q hq
  have htgt : IsZero ((SheafOfModules.evaluation O (.op U)).obj
      ((DerivedCategory.homologyFunctor (SheafOfModules.{wModule} O) q).obj
        ((DerivedCategory.TStructure.t.truncGE a).obj K))) :=
    Functor.map_isZero _ (DerivedCategory.isZero_of_isGE _ a q hq)
  exact ⟨0, hsrc.eq_of_src _ _, htgt.eq_of_src _ _⟩

/-- The edge morphism in degree `a` is an isomorphism at `τ_{≥ a}K`, for every `K`. -/
theorem isIso_hypercohomologyEdge_app_truncGE_self (U : C)
    (K : DerivedCategory (SheafOfModules.{wModule} O)) (a : ℤ) :
    IsIso ((hypercohomologyEdge O U a).app
      ((DerivedCategory.TStructure.t.truncGE a).obj K)) := by
  obtain ⟨_, _⟩ := exists_isTriangulated_derivedSections O U
  obtain ⟨δ, hδ⟩ := DCAG.TruncationLevel.exists_distTriang_truncGE
    DerivedCategory.TStructure.t a (a + 1) (by lia) K
  have hsheaf := DerivedCategory.isIso_homologyMap_mor₁ _ hδ a
    (DerivedCategory.isZero_of_isGE
      ((DerivedCategory.TStructure.t.truncGE (a + 1)).obj K) (a + 1) a (by lia))
    (DerivedCategory.isZero_of_isGE
      ((DerivedCategory.TStructure.t.truncGE (a + 1)).obj K) (a + 1) (a - 1) (by lia))
  have hsec := DerivedCategory.isIso_homologyMap_mor₁ _
    ((derivedSections O U).map_distinguished _ hδ) a
    (DCAG.DerivedFunctor.isZero_homology_totalRightDerived_obj
      (SheafOfModules.evaluation O (.op U))
      ((DerivedCategory.TStructure.t.truncGE (a + 1)).obj K) (a + 1) a (by lia))
    (DCAG.DerivedFunctor.isZero_homology_totalRightDerived_obj
      (SheafOfModules.evaluation O (.op U))
      ((DerivedCategory.TStructure.t.truncGE (a + 1)).obj K) (a + 1) (a - 1) (by lia))
  exact (isIso_hypercohomologyEdge_app_iff_of_isIso_map O U a
    ((DerivedCategory.TStructure.t.truncLTι (a + 1)).app
      ((DerivedCategory.TStructure.t.truncGE a).obj K)) hsec hsheaf).1
    (isIso_hypercohomologyEdge_app_truncLTGE O U K a)

/-- The case `q = a + n` of `isIso_hypercohomologyEdge_app_truncGE`. -/
private lemma isIso_hypercohomologyEdge_app_truncGE_aux (U : C)
    (K : DerivedCategory (SheafOfModules.{wModule} O))
    (hK : ∀ (q : ℤ) (p : ℕ), 0 < p →
      IsZero (((SheafOfModules.evaluation O (.op U)).rightDerived p).obj
        ((DerivedCategory.homologyFunctor (SheafOfModules.{wModule} O) q).obj K))) :
    ∀ (n : ℕ) (a q : ℤ), q = a + n →
      IsIso ((hypercohomologyEdge O U q).app
        ((DerivedCategory.TStructure.t.truncGE a).obj K)) := by
  obtain ⟨_, _⟩ := exists_isTriangulated_derivedSections O U
  intro n
  induction n with
  | zero =>
    intro a q hq
    obtain rfl : q = a := by simpa using hq
    exact isIso_hypercohomologyEdge_app_truncGE_self O U K q
  | succ n ih =>
    intro a q hq
    obtain ⟨δ, hδ⟩ := DCAG.TruncationLevel.exists_distTriang_truncGE
      DerivedCategory.TStructure.t a (a + 1) (by lia) K
    have hLE := isLE_truncLTGE O K a
    have hsheaf := DerivedCategory.isIso_homologyMap_mor₂ _ hδ q
      (DerivedCategory.isZero_of_isLE
        ((DerivedCategory.TStructure.t.truncLTGE a (a + 1)).obj K) a q (by lia))
      (DerivedCategory.isZero_of_isLE
        ((DerivedCategory.TStructure.t.truncLTGE a (a + 1)).obj K) a (q + 1) (by lia))
    have hsec := DerivedCategory.isIso_homologyMap_mor₂ _
      ((derivedSections O U).map_distinguished _ hδ) q
      (isZero_homology_derivedSections_truncLTGE O U K a (a + 1) rfl (hK a) q (by lia))
      (isZero_homology_derivedSections_truncLTGE O U K a (a + 1) rfl (hK a) (q + 1) (by lia))
    exact (isIso_hypercohomologyEdge_app_iff_of_isIso_map O U q
      ((DerivedCategory.TStructure.t.natTransTruncGEOfLE a (a + 1) (by lia)).app K)
      hsec hsheaf).2 (ih (a + 1) q (by lia))

/-- If the cohomology sheaves of `K` have no higher cohomology over `U`, then the edge morphism is
an isomorphism at `τ_{≥ a}K` in every degree. This is the bounded below case of [Stacks, Tag
0BKZ]. -/
theorem isIso_hypercohomologyEdge_app_truncGE (U : C)
    (K : DerivedCategory (SheafOfModules.{wModule} O))
    (hK : ∀ (q : ℤ) (p : ℕ), 0 < p →
      IsZero (((SheafOfModules.evaluation O (.op U)).rightDerived p).obj
        ((DerivedCategory.homologyFunctor (SheafOfModules.{wModule} O) q).obj K)))
    (a q : ℤ) :
    IsIso ((hypercohomologyEdge O U q).app
      ((DerivedCategory.TStructure.t.truncGE a).obj K)) := by
  rcases lt_or_ge q a with hq | hq
  · exact isIso_hypercohomologyEdge_app_truncGE_of_lt O U K a q hq
  · exact isIso_hypercohomologyEdge_app_truncGE_aux O U K hK (q - a).toNat a q (by lia)

end DCAG.Cohomology.HypercohomologyEdge

end

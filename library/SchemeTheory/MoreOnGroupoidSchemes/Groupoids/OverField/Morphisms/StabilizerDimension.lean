/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Groupoids/OverField/Morphisms/StabilizerDimension.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings,
proofs.
-/
module

public import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import SchemeTheory.GroupoidSchemes.Stabilizer.Basic
public import SchemeTheory.MoreOnGroupoidSchemes.Groupoids.OverField.Morphisms.Dimension
public import SchemeTheory.MoreOnGroupoidSchemes.OverPullback
public import SchemeTheory.Varieties.Defs.BaseFieldUniqueness
import SchemeTheory.Varieties.Defs.Dimension.Components

/-!
# The dimension of the stabilizer of a groupoid scheme over a field

## Main results

* `AlgebraicGeometry.GroupoidScheme.topologicalKrullDim_arrows_eq_stabilizer`: for a groupoid scheme
  with `U = Spec k` and `s` and `t` locally of finite type, `R` and the stabilizer have the same
  dimension.

## References

* [Stacks Project, Tag 04MI](https://stacks.math.columbia.edu/tag/04MI)
* [Stacks Project, Tag 04MK](https://stacks.math.columbia.edu/tag/04MK)
* [Stacks Project, Tag 04MQ](https://stacks.math.columbia.edu/tag/04MQ)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open CartesianMonoidalCategory MonoidalCategory
open DCAG.Groupoids

universe u

namespace AlgebraicGeometry

/-- Let `X` be connected and reduced, and locally of finite type over two fields. Then a global
function that is integral over the one field is integral over the other. -/
private theorem isIntegralElem_baseField_of_isIntegralElem (k₁ k₂ : Type u) [Field k₁] [Field k₂]
    (X : Scheme.{u}) (a : X ⟶ Spec (.of k₁)) (b : X ⟶ Spec (.of k₂))
    [LocallyOfFiniteType a] [LocallyOfFiniteType b] [ConnectedSpace X] [IsReduced X]
    (s : Γ(X, ⊤)) (hs : ((Scheme.ΓSpecIso (.of k₁)).inv ≫ a.appTop).hom.IsIntegralElem s) :
    ((Scheme.ΓSpecIso (.of k₂)).inv ≫ b.appTop).hom.IsIntegralElem s := by
  let _ : Algebra k₁ Γ(X, ⊤) := ((Scheme.ΓSpecIso (.of k₁)).inv ≫ a.appTop).hom.toAlgebra
  let _ : Algebra k₂ Γ(X, ⊤) := ((Scheme.ΓSpecIso (.of k₂)).inv ≫ b.appTop).hom.toAlgebra
  exact Subalgebra.mem_toSubring.mp
    ((SetLike.ext_iff.mp (integralClosure_baseField_toSubring_eq k₁ k₂ X a b) s).mp
      (Subalgebra.mem_toSubring.mpr hs))

/-- The value at a section of `h : X ⟶ Spec k` of the function on `X` that `a ∈ k` defines is `a`.
-/
private theorem section_appTop_appTop (k : Type u) [Field k] {X : Scheme.{u}}
    (h : X ⟶ Spec (.of k)) (σ : Spec (.of k) ⟶ X) (hσ : σ ≫ h = 𝟙 _) (a : k) :
    (σ.appTop ≫ (Scheme.ΓSpecIso (.of k)).hom).hom
      (((Scheme.ΓSpecIso (.of k)).inv ≫ h.appTop).hom a) = a := by
  have e : ((Scheme.ΓSpecIso (.of k)).inv ≫ h.appTop) ≫ σ.appTop ≫ (Scheme.ΓSpecIso (.of k)).hom =
      𝟙 _ := by
    rw [Category.assoc, ← Scheme.Hom.comp_appTop_assoc, hσ, Scheme.Hom.id_appTop,
      Category.id_comp, Iso.inv_hom_id]
  exact congrArg (fun q ↦ q.hom a) e

/-- Let `X` be connected and reduced and `f, g : X ⟶ Spec k` locally of finite type with a common
section. Then `f = g`. -/
theorem eq_of_common_section_to_spec_field
    (k : Type u) [Field k] (X : Scheme.{u})
    (f g : X ⟶ Spec (.of k)) (σ : Spec (.of k) ⟶ X) (hσf : σ ≫ f = 𝟙 _) (hσg : σ ≫ g = 𝟙 _)
    [LocallyOfFiniteType f] [LocallyOfFiniteType g] [ConnectedSpace X] [IsReduced X] :
    f = g := by
  let ψ (h : X ⟶ Spec (.of k)) : k →+* Γ(X, ⊤) := ((Scheme.ΓSpecIso (.of k)).inv ≫ h.appTop).hom
  let ev : Γ(X, ⊤) →+* k := (σ.appTop ≫ (Scheme.ΓSpecIso (.of k)).hom).hom
  let : Algebra k Γ(X, ⊤) := (ψ g).toAlgebra
  let A : Subalgebra k Γ(X, ⊤) := integralClosure k Γ(X, ⊤)
  have hA : IsField A := AlgebraicGeometry.integralClosure_globalSections_isField k X g
  have hker (c : A) (hc : ev c.1 = 0) : c = 0 := by
    by_contra hne
    obtain ⟨d, hd⟩ := hA.mul_inv_cancel hne
    exact one_ne_zero (by simpa [hc] using (congrArg (fun z : A ↦ ev z.1) hd).symm : (1 : k) = 0)
  have hmem (h : X ⟶ Spec (.of k)) [LocallyOfFiniteType h] (a : k) : ψ h a ∈ A :=
    isIntegralElem_baseField_of_isIntegralElem k k X h g _ (RingHom.isIntegralElem_map _)
  refine ext_to_Spec (CommRingCat.hom_ext (RingHom.ext fun a ↦ ?_))
  have h : (⟨ψ f a, hmem f a⟩ : A) - ⟨ψ g a, hmem g a⟩ = 0 := by
    refine hker _ ?_
    change ev (ψ f a - ψ g a) = 0
    rw [map_sub, section_appTop_appTop k f σ hσf, section_appTop_appTop k g σ hσg, sub_self]
  exact congrArg Subtype.val (sub_eq_zero.mp h)

namespace GroupoidScheme

/-- An irreducible component is the image of a reduced and irreducible closed subscheme, through
which every morphism from a reduced scheme with image in the component factors. -/
private theorem exists_isClosedImmersion_range_eq_irreducibleComponent {X : Scheme.{u}} (x : X) :
    ∃ (Z : Scheme.{u}) (i : Z ⟶ X), IsClosedImmersion i ∧ IsReduced Z ∧ IrreducibleSpace Z ∧
      Set.range i = irreducibleComponent x ∧ ∀ {T : Scheme.{u}} [IsReduced T] (p : T ⟶ X),
        Set.range p ⊆ irreducibleComponent x → ∃ σ : T ⟶ Z, σ ≫ i = p := by
  have hx := irreducibleComponent_mem_irreducibleComponents x
  let I := Scheme.IdealSheafData.vanishingIdeal
    (⟨irreducibleComponent x, isClosed_of_mem_irreducibleComponents _ hx⟩ : Closeds X)
  have hI : Set.range I.subschemeι = irreducibleComponent x :=
    Scheme.IdealSheafData.range_subschemeι_vanishingIdeal _
  refine ⟨I.subscheme, I.subschemeι, inferInstance,
    Scheme.IdealSheafData.isReduced_subscheme_vanishingIdeal _,
    Scheme.IdealSheafData.irreducibleSpace_subscheme X I (hI ▸ hx.1), hI, fun p hp ↦ ?_⟩
  exact (Scheme.IdealSheafData.exists_lift_subschemeι_iff_range_subset_support I p).2
    (by rwa [← I.range_subschemeι, hI])

/-- A closed subscheme of `R` on which `s = t` is a closed subscheme of the stabilizer. -/
private theorem exists_isClosedImmersion_stabilizer {S : Scheme.{u}} (G : GroupoidScheme S)
    [IsClosedImmersion (stabilizerArrow G)] {Z : Scheme.{u}} (i : Z ⟶ G.arrows.left)
    [IsClosedImmersion i] (h : i ≫ G.source.left = i ≫ G.target.left) :
    ∃ q : Z ⟶ (stabilizer G).left, IsClosedImmersion q := by
  let a : Over.mk (i ≫ G.arrows.hom) ⟶ G.arrows := Over.homMk i
  have ht : a ≫ G.target = a ≫ G.source := Over.OverMorphism.ext h.symm
  have ha : a ≫ sourceTarget G = (a ≫ G.source) ≫ diagonal G := by
    apply hom_ext
    · simp only [Category.assoc, sourceTarget, diagonal, lift_fst, Category.comp_id, ht]
    · simp only [Category.assoc, sourceTarget, diagonal, lift_snd, Category.comp_id]
  let q := (pullback.lift a (a ≫ G.source) ha).left
  have hq : q ≫ stabilizerArrow G = i :=
    congrArg Over.Hom.left (pullback.lift_fst a (a ≫ G.source) ha)
  have : IsClosedImmersion (q ≫ stabilizerArrow G) := by rwa [hq]
  exact ⟨q, .of_comp_isClosedImmersion q (stabilizerArrow G)⟩

/-- Let `U = Spec k` and `s` and `t` be locally of finite type. Then `s = t` on a connected and
reduced closed subscheme `Z` of `R` through which the identity factors. -/
private theorem source_eq_target_of_identity_factors {S : Scheme.{u}} (G : GroupoidScheme S)
    {k : Type u} [Field k] (e : G.objects.left ≅ Spec (.of k))
    [LocallyOfFiniteType G.source.left] [LocallyOfFiniteType G.target.left] {Z : Scheme.{u}}
    [ConnectedSpace Z] [IsReduced Z] (i : Z ⟶ G.arrows.left) [IsClosedImmersion i]
    (σ : Spec (.of k) ⟶ Z) (hσ : σ ≫ i = e.inv ≫ G.identity.left) :
    i ≫ G.source.left = i ≫ G.target.left := by
  have h (u : G.arrows.left ⟶ G.objects.left) (hu : G.identity.left ≫ u = 𝟙 _) :
      σ ≫ (i ≫ u) ≫ e.hom = 𝟙 _ := by
    rw [← Category.assoc, ← Category.assoc, hσ, Category.assoc e.inv, hu, Category.comp_id,
      Iso.inv_hom_id]
  exact (cancel_mono e.hom).mp (eq_of_common_section_to_spec_field k Z _ _ σ
    (h _ (identity_left_comp_source_left G)) (h _ (identity_left_comp_target_left G)))

/-- Let `(U, R, s, t, c)` be a groupoid scheme with `U = Spec k` and `s` and `t` locally of finite
type. Then `R` and the stabilizer have the same dimension. -/
@[stacks 04MQ]
theorem topologicalKrullDim_arrows_eq_stabilizer
    {S : Scheme.{u}} (G : GroupoidScheme S)
    {k : Type u} [Field k] (e : G.objects.left ≅ Spec (.of k))
    [LocallyOfFiniteType G.source.left] [LocallyOfFiniteType G.target.left] :
    topologicalKrullDim G.arrows.left = topologicalKrullDim (stabilizer G).left := by
  have : Subsingleton G.objects.left :=
    ⟨fun _ _ ↦ e.hom.homeomorph.injective (Subsingleton.elim _ _)⟩
  have : IsSeparated G.objects.hom :=
    isSeparated_of_injective G.objects.hom fun a b _ ↦ Subsingleton.elim a b
  have : IsClosedImmersion (stabilizerArrow G) := by
    have hdiag : IsClosedImmersion (diagonal G).left := by
      change IsClosedImmersion (Limits.pullback.diagonal G.objects.hom)
      infer_instance
    exact IsClosedImmersion.isStableUnderBaseChange.of_isPullback
      (overFibreProduct_isPullback (sourceTarget G) (diagonal G)).flip hdiag
  let x : G.arrows.left := (e.inv ≫ G.identity.left) (default : Spec (.of k))
  obtain ⟨Z, i, _, _, _, hi, hlift⟩ := exists_isClosedImmersion_range_eq_irreducibleComponent x
  obtain ⟨σ, hσ⟩ := hlift (e.inv ≫ G.identity.left) (by
    rintro _ ⟨z, rfl⟩
    rw [Subsingleton.elim z default]
    exact mem_irreducibleComponent)
  obtain ⟨q, _⟩ := exists_isClosedImmersion_stabilizer G i
    (source_eq_target_of_identity_factors G e i σ hσ)
  refine le_antisymm ?_
    (stabilizerArrow G).isClosedEmbedding.isEmbedding.isInducing.topologicalKrullDim_le
  have hZ := irreducibleComponent_mem_irreducibleComponents x
  have hdim : topologicalKrullDim G.arrows.left = topologicalKrullDim (irreducibleComponent x) := by
    rw [topologicalKrullDim_arrows_eq_topologicalKrullDimAt G e x,
      topologicalKrullDimAt_eq_iSup_irreducibleComponents k G.arrows.left (G.source.left ≫ e.hom) x]
    refine le_antisymm (iSup₂_le fun W hW ↦ (equidimensional_arrows G e W hW.1 _ hZ).le) ?_
    exact le_iSup_of_le _ (le_iSup_of_le ⟨hZ, mem_irreducibleComponent⟩ le_rfl)
  rw [hdim, ← hi, ← IsHomeomorph.topologicalKrullDim_eq _ i.isEmbedding.toHomeomorph.isHomeomorph]
  exact q.isClosedEmbedding.isEmbedding.isInducing.topologicalKrullDim_le

end GroupoidScheme

end AlgebraicGeometry

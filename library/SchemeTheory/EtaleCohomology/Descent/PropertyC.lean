/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/EtaleCohomology/Descent/PropertyC.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings, proofs.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import SchemeTheory.EtaleCohomology.Descent.FiniteCaseAssembly
public import SchemeTheory.EtaleCohomology.Descent.FiniteCaseDecomposition
public import SchemeTheory.EtaleCohomology.Descent.FiniteCaseIdempotents
public import SchemeTheory.EtaleCohomology.Descent.FiniteCaseTrim
public import SchemeTheory.EtaleCohomology.Descent.FiniteCaseTrivialize
public import SchemeTheory.EtaleCohomology.Descent.LimitPresentation
public import SchemeTheory.EtaleCohomology.Descent.ShrunkStagePrime
public import SchemeTheory.MorphismsOfSchemes.Descent.Germs.EtaleQuasiFinite
public import SchemeTheory.Schemes.ResidueFieldMapFromSpec
public import SchemeTheory.TopologiesOnSchemes.Vtopology.CoveringExistence
import Mathlib.AlgebraicGeometry.Sites.Fpqc
import SchemeTheory.EtaleCohomology.Descent.IntegralCase

/-!
# Property (C) of a morphism of schemes

## Main definitions

* `DCAG.EtaleCohomology.HasPropertyC`: base changes of étale `Y`-schemes cover all étale
  `X`-schemes, for a morphism `X ⟶ Y`.

## Main results

* `DCAG.EtaleCohomology.hasPropertyC_of_isIntegralHom_of_isClosedEmbedding`: an integral morphism
  that is a closed embedding has property (C).

## References

* [Stacks Project, Tag 04DW](https://stacks.math.columbia.edu/tag/04DW)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry

universe u

namespace DCAG.EtaleCohomology

/-- A morphism `f : X ⟶ Y` has property (C) if every étale `X`-scheme `U` receives a surjection
`X ×_Y V ⟶ U` over `X` from the base change of an étale `Y`-scheme `V`. -/
def HasPropertyC {X Y : Scheme.{u}} (f : X ⟶ Y) : Prop :=
  ∀ {U : Scheme.{u}} (g : U ⟶ X), Etale g →
    ∃ (V : Scheme.{u}) (v : V ⟶ Y), Etale v ∧
      ∃ h : pullback f v ⟶ U, Surjective h ∧ h ≫ g = pullback.fst f v

/-- A point `u` of a locally quasi-finite `X`-scheme has a neighbourhood that contains no other
point of its fibre. -/
private lemma exists_opens_isolating_fiber {U X : Scheme.{u}} (g : U ⟶ X)
    [LocallyQuasiFinite g] (u : U) :
    ∃ W : U.Opens, u ∈ W.1 ∧ ∀ z ∈ W.1, g z = g u → z = u := by
  have hiso : IsOpen ({g.asFiber u} : Set (g.fiber (g u))) := isOpen_discrete _
  let e := g.fiberHomeo (g u)
  let F : Set U := g ⁻¹' {g u}
  let pt : F := ⟨u, rfl⟩
  have hsub : IsOpen ({pt} : Set F) := by
    have himage : e '' ({g.asFiber u} : Set (g.fiber (g u))) = {pt} := by
      rw [Set.image_singleton]
      congr 1
      apply Subtype.ext
      simp [e, pt]
    rw [← himage]
    exact e.isOpen_image.mpr hiso
  obtain ⟨W, hW, hWpre⟩ := Topology.IsInducing.subtypeVal.isOpen_iff.mp hsub
  refine ⟨⟨W, hW⟩, ?_, ?_⟩
  · change pt ∈ Subtype.val ⁻¹' W
    rw [hWpre]
    exact Set.mem_singleton pt
  · intro z hz hzg
    have hz' : (⟨z, hzg⟩ : F) ∈ Subtype.val ⁻¹' W := hz
    rw [hWpre] at hz'
    exact congrArg Subtype.val (Set.mem_singleton_iff.mp hz')

/-- Let `f : X ⟶ Y` be a closed embedding and `g : U ⟶ X` étale. There is an open `T ⊆ Y` such that
`g` defines an étale surjection `U ⟶ X ×_Y T`. -/
private lemma exists_etale_surjection_to_opens {X Y U : Scheme.{u}} (f : X ⟶ Y)
    (hf : Topology.IsClosedEmbedding f) (g : U ⟶ X) [Etale g] :
    ∃ (T : Y.Opens) (m : U ⟶ pullback f T.ι), Etale m ∧ Surjective m ∧
      m ≫ pullback.fst f T.ι = g := by
  obtain ⟨T, hT, hTg⟩ := hf.isInducing.isOpen_iff.1 g.isOpenMap.isOpen_range
  let T : Y.Opens := ⟨T, hT⟩
  have hmem (x : X) : f x ∈ T ↔ x ∈ Set.range g := Set.ext_iff.1 hTg x
  have hrange : Set.range (g ≫ f) ⊆ Set.range T.ι := by
    rw [T.range_ι]
    rintro _ ⟨z, rfl⟩
    exact (hmem (g z)).2 ⟨z, rfl⟩
  let m : U ⟶ pullback f T.ι := pullback.lift g (IsOpenImmersion.lift T.ι (g ≫ f) hrange)
    (IsOpenImmersion.lift_fac _ _ _).symm
  have hm : m ≫ pullback.fst f T.ι = g := pullback.lift_fst _ _ _
  have : Etale (m ≫ pullback.fst f T.ι) := hm ▸ ‹_›
  refine ⟨T, m, Etale.of_comp m (pullback.fst f T.ι), ⟨fun p ↦ ?_⟩, hm⟩
  obtain ⟨z, hz⟩ := (hmem (pullback.fst f T.ι p)).1 (by
    rw [← Scheme.Hom.comp_apply, pullback.condition, Scheme.Hom.comp_apply]
    exact (pullback.snd f T.ι p).2)
  refine ⟨z, (pullback.fst f T.ι).isOpenEmbedding.injective ?_⟩
  rw [← Scheme.Hom.comp_apply, hm, hz]

/-- Let `f : X ⟶ Y` be integral and a closed embedding, `g : U ⟶ X` étale and `u ∈ U`. There are an
étale `Y`-scheme `V` and a morphism `h : X ×_Y V ⟶ U` over `X` with the image of `u` in the image of
`X ×_Y V`. -/
private lemma exists_etale_dominating_at_image {X Y U : Scheme.{u}} (f : X ⟶ Y) [IsIntegralHom f]
    (hf : Topology.IsClosedEmbedding f) (g : U ⟶ X) [Etale g] (u : U) :
    ∃ (V : Scheme.{u}) (v : V ⟶ Y), Etale v ∧
      ∃ h : pullback f v ⟶ U, h ≫ g = pullback.fst f v ∧ ∃ z, g (h z) = g u := by
  obtain ⟨T, m, _, _, hm⟩ := exists_etale_surjection_to_opens f hf g
  obtain ⟨N, L, D, idx, ε, α, hα⟩ := hasEtaleLocalDecompositionAt_of_isIntegralHom
    (pullback.snd f T.ι)
    (Scheme.Cover.mkOfCovers PUnit.{u + 1} (fun _ ↦ U) (fun _ ↦ m)
      (fun x ↦ ⟨⟨⟩, m.surjective x⟩) fun _ ↦ ‹_›) (pullback.snd f T.ι (m u))
  have hα' : Sigma.desc α ≫ m = ε.hom ≫ pullback.fst _ N.toBase :=
    Sigma.hom_ext _ _ fun l ↦ (Sigma.ι_comp_desc_assoc _ _ _).trans (hα l)
  let h : pullback f (N.toBase ≫ T.ι) ⟶ U :=
    (pullbackLeftPullbackSndIso f T.ι N.toBase).inv ≫ ε.inv ≫ Sigma.desc α
  have hh : h ≫ g = pullback.fst f (N.toBase ≫ T.ι) := by
    simp only [h, ← hm, Category.assoc, reassoc_of% hα', Iso.inv_hom_id_assoc,
      pullbackLeftPullbackSndIso_inv_fst]
  have hu : (g ≫ f) u = T.ι (pullback.snd f T.ι (m u)) := by
    rw [← hm, Category.assoc, pullback.condition, Scheme.Hom.comp_apply, Scheme.Hom.comp_apply]
  obtain ⟨z, hz, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := f) (g := N.toBase ≫ T.ι)
    (g u) N.point (by
      rw [Scheme.Hom.comp_apply, N.map_point, ← hu, Scheme.Hom.comp_apply])
  exact ⟨N.scheme, N.toBase ≫ T.ι, inferInstance, h, hh, z, by
    rw [← Scheme.Hom.comp_apply, hh, hz]⟩

/-- Let `f : X ⟶ Y` be integral and a closed embedding, `U` an étale `X`-scheme and `u ∈ U`. There
are an étale `Y`-scheme `V` and a morphism `X ×_Y V ⟶ U` over `X` with `u` in its image. -/
private lemma exists_etale_dominating_at_point {X Y U : Scheme.{u}} (f : X ⟶ Y) [IsIntegralHom f]
    (hf : Topology.IsClosedEmbedding f) (g : U ⟶ X) [Etale g] (u : U) :
    ∃ (V : Scheme.{u}) (v : V ⟶ Y), Etale v ∧
      ∃ h : pullback f v ⟶ U, h ≫ g = pullback.fst f v ∧ ∃ z, h z = u := by
  have : LocallyQuasiFinite g := (locallyQuasiFinite_of_etale g).2
  obtain ⟨W, huW, hW⟩ := exists_opens_isolating_fiber g u
  obtain ⟨V, v, hv, h, hh, z, hz⟩ := exists_etale_dominating_at_image f hf (W.ι ≫ g) ⟨u, huW⟩
  refine ⟨V, v, hv, h ≫ W.ι, (Category.assoc _ _ _).trans hh, z, ?_⟩
  rw [Scheme.Hom.comp_apply]
  exact hW _ (h z).2 hz

/-- An integral morphism that is a closed embedding of topological spaces has property (C). -/
@[stacks 04DW]
theorem hasPropertyC_of_isIntegralHom_of_isClosedEmbedding
    {X Y : Scheme.{u}} (f : X ⟶ Y) [IsIntegralHom f] (hf : Topology.IsClosedEmbedding f) :
    HasPropertyC f := by
  intro U g _
  choose V v hv h hh z hz using fun x : U ↦ exists_etale_dominating_at_point f hf g x
  let q (i : U) : pullback f (v i) ⟶ pullback f (Sigma.desc v) :=
    pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ Sigma.ι V i) (by simp [pullback.condition])
  have hq (i : U) : q i ≫ pullback.fst f _ = pullback.fst f (v i) := pullback.lift_fst _ _ _
  have hq' (i : U) : q i ≫ pullback.snd f _ = pullback.snd f (v i) ≫ Sigma.ι V i :=
    pullback.lift_snd _ _ _
  have : IsIso (Sigma.desc q) := isIso_sigmaDesc_of_isPullback fun i ↦
    .of_right (by simpa [hq] using IsPullback.of_hasPullback f (v i)) (hq' i) (.of_hasPullback f _)
  let k : pullback f (Sigma.desc v) ⟶ U := inv (Sigma.desc q) ≫ Sigma.desc h
  have hk (i : U) : q i ≫ k = h i := by
    rw [← Sigma.ι_comp_desc q i, Category.assoc, IsIso.hom_inv_id_assoc, Sigma.ι_comp_desc]
  have : IsZariskiLocalAtSource (@Etale : MorphismProperty Scheme.{u}) :=
    HasRingHomProperty.instIsZariskiLocalAtSource (P := @Etale)
  refine ⟨∐ V, Sigma.desc v, IsZariskiLocalAtSource.sigmaDesc hv, k, ⟨fun x ↦ ⟨q x (z x), ?_⟩⟩, ?_⟩
  · rw [← Scheme.Hom.comp_apply, hk, hz]
  · rw [← cancel_epi (Sigma.desc q)]
    exact Sigma.hom_ext _ _ fun i ↦ by simp [reassoc_of% hk, hh, hq]

end DCAG.EtaleCohomology

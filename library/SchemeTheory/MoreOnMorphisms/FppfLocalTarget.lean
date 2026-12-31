/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Morphisms/CohenMacaulay/FppfLocalTarget.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import Mathlib.AlgebraicGeometry.Sites.Proetale
public import Mathlib.LinearAlgebra.Matrix.Rank
public import SchemeTheory.Descent.FiniteLocallyFree.FpqcDescent
public import SchemeTheory.Descent.LocalOnSource.Fpqc
public import SchemeTheory.Descent.LocalProperties.Noetherian
public import SchemeTheory.Descent.Morphisms.SyntomicScheme
public import SchemeTheory.Descent.QuasiCoherent.TopologyComparison
public import SchemeTheory.EtaleCohomology.Topologies.Fpqc.FinerTopologies
public import SchemeTheory.MoreOnMorphisms.BaseChange
public import SchemeTheory.MoreOnMorphisms.Composition
public import SchemeTheory.MoreOnMorphisms.Fibres
public import SchemeTheory.MoreOnMorphisms.SyntomicFibres
public import SchemeTheory.MorphismsOfSchemes.Syntomic.Comp
public import SchemeTheory.MorphismsOfSchemes.Syntomic.OpenImmersion

/-!
# Cohen–Macaulay morphisms are fppf local on the target and syntomic local on the source

## Main definitions

* `AlgebraicGeometry.cohenMacaulayWithLocallyNoetherianFibers`: the property of morphisms to have
  locally Noetherian fibres and to be Cohen–Macaulay.

## Main results

* `AlgebraicGeometry.cohenMacaulayWithLocallyNoetherianFibers_iff`: it is equivalent to being flat
  with Cohen–Macaulay fibres.
* `AlgebraicGeometry.cohenMacaulayWithLocallyNoetherianFibers_isLocalAtTarget_fppf`,
  `AlgebraicGeometry.cohenMacaulayWithLocallyNoetherianFibers_isLocalAtSource_syntomic`: it is local
  on the target for fppf coverings and on the source for syntomic coverings.
* `AlgebraicGeometry.isLocallyNoetherian_fiber_pullback_iff`: along a morphism locally of finite
  type, a fibre is locally Noetherian if and only if that of the base change is.

## References

* [Stacks Project, Tag 045V](https://stacks.math.columbia.edu/tag/045V)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry

/-- Being a Cohen–Macaulay scheme is invariant under isomorphisms. -/
public theorem isCohenMacaulay_iff_of_iso {X Y : Scheme.{u}} (e : X ≅ Y) :
    IsCohenMacaulay X ↔ IsCohenMacaulay Y := by
  have key : ∀ {A B : Scheme.{u}}, (A ≅ B) → IsCohenMacaulay A → IsCohenMacaulay B := by
    intro A B e hA
    obtain ⟨hNA, hstA⟩ := ((isCohenMacaulay_tfae_stalk A).out 1 2 rfl rfl).mp hA
    have _ : IsLocallyNoetherian A := hNA
    have _ : IsLocallyNoetherian B := isLocallyNoetherian_of_isOpenImmersion e.inv
    refine ((isCohenMacaulay_tfae_stalk B).out 2 1 rfl rfl).mp ⟨inferInstance, fun b ↦ ?_⟩
    have hab : e.hom.base (e.inv.base b) = b := by simp
    obtain ⟨_, hCM⟩ := hstA (e.inv.base b)
    have _ : IsIso (e.hom.stalkMap (e.inv.base b)) :=
      ((isIso_iff_isIso_stalkMap e.hom).mp inferInstance).2 _
    refine ⟨inferInstance, ?_⟩
    rw [← hab]
    exact (isCohenMacaulayLocalRing_iff_of_ringEquiv
      (asIso (e.hom.stalkMap (e.inv.base b))).commRingCatIsoToRingEquiv).mpr hCM
  exact ⟨key e, key e.symm⟩

/-- Let `g` be locally of finite type.  The fibre of `f` over `g y'` is locally Noetherian if and
only if the fibre over `y'` of the base change of `f` is. -/
public theorem isLocallyNoetherian_fiber_pullback_iff {X Y Y' : Scheme.{u}}
    (f : X ⟶ Y) (g : Y' ⟶ Y) [LocallyOfFiniteType g] (y' : Y') :
    IsLocallyNoetherian (f.fiber (g.base y')) ↔
      IsLocallyNoetherian ((pullback.snd f g).fiber y') := by
  let _ : Algebra (Y.residueField (g.base y')) (Y'.residueField y') :=
    (g.residueFieldMap y').hom.toAlgebra
  have _ : Algebra.EssFiniteType (Y.residueField (g.base y')) (Y'.residueField y') :=
    residueField_essFiniteType_of_locallyOfFiniteType g y'
  have he : CommRingCat.ofHom (g.residueFieldMap y').hom = g.residueFieldMap y' := by ext; rfl
  have hbc := isLocallyNoetherian_baseChange_iff (Y.residueField (g.base y'))
    (Y'.residueField y') (f.fiber (g.base y')) (f.fiberToSpecResidueField (g.base y'))
  rw [RingHom.algebraMap_toAlgebra, he] at hbc
  exact hbc.trans ⟨fun _ ↦ isLocallyNoetherian_of_isOpenImmersion (fiberPullbackIso f g y').hom,
    fun _ ↦ isLocallyNoetherian_of_isOpenImmersion (fiberPullbackIso f g y').inv⟩

/-- The property of morphisms to have locally Noetherian fibres and to be Cohen–Macaulay. -/
public abbrev cohenMacaulayWithLocallyNoetherianFibers : MorphismProperty Scheme.{u} :=
  fun _ _ f ↦ ∃ hf : ∀ y, IsLocallyNoetherian (f.fiber y), Scheme.Hom.IsCohenMacaulay f hf

/-- A morphism has locally Noetherian fibres and is Cohen–Macaulay if and only if it is flat and its
fibres are Cohen–Macaulay schemes. -/
public theorem cohenMacaulayWithLocallyNoetherianFibers_iff {X Y : Scheme.{u}} (f : X ⟶ Y) :
    cohenMacaulayWithLocallyNoetherianFibers f ↔
      Flat f ∧ ∀ y : Y, IsCohenMacaulay (f.fiber y) := by
  refine ⟨fun ⟨hf, hcm⟩ ↦ (isCohenMacaulay_iff_flat_and_fibers f hf).mp hcm, ?_⟩
  rintro ⟨hflat, hfib⟩
  exact ⟨fun y ↦ (((isCohenMacaulay_tfae_stalk (f.fiber y)).out 1 2 rfl rfl).mp (hfib y)).1,
    (isCohenMacaulay_iff_flat_and_fibers f _).mpr ⟨hflat, hfib⟩⟩

/-- The isomorphism between the fibres of two isomorphic morphisms. -/
public noncomputable def fiberIsoOfArrowIso {X Y X' Y' : Scheme.{u}}
    (f : X ⟶ Y) (g : X' ⟶ Y') (e : Arrow.mk f ≅ Arrow.mk g) (y : Y) :
    f.fiber y ≅ g.fiber (e.hom.right.base y) := by
  have _ : IsIso e.hom.left := by dsimp; infer_instance
  have _ : IsIso e.hom.right := by dsimp; infer_instance
  have h₁ : f ≫ e.hom.right = e.hom.left ≫ g := e.hom.w.symm
  have h₂ : Y.fromSpecResidueField y ≫ e.hom.right =
      Spec.map (e.hom.right.residueFieldMap y) ≫
        Y'.fromSpecResidueField (e.hom.right.base y) :=
    (Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField e.hom.right y).symm
  have _ : IsIso (Spec.map (e.hom.right.residueFieldMap y)) := inferInstance
  exact @asIso Scheme.{u} Scheme.instCategory _ _
    (pullback.map f (Y.fromSpecResidueField y) g
      (Y'.fromSpecResidueField (e.hom.right.base y)) e.hom.left
      (Spec.map (e.hom.right.residueFieldMap y)) e.hom.right h₁ h₂)
    (pullback.map_isIso f (Y.fromSpecResidueField y) g
      (Y'.fromSpecResidueField (e.hom.right.base y)) e.hom.left
      (Spec.map (e.hom.right.residueFieldMap y)) e.hom.right h₁ h₂)

/-- Having locally Noetherian fibres and being Cohen–Macaulay is invariant under isomorphisms of
morphisms. -/
public instance cohenMacaulayWithLocallyNoetherianFibers_respectsIso :
    MorphismProperty.RespectsIso
      (cohenMacaulayWithLocallyNoetherianFibers : MorphismProperty Scheme.{u}) := by
  refine MorphismProperty.RespectsIso.of_respects_arrow_iso
    cohenMacaulayWithLocallyNoetherianFibers ?_
  intro a b e h
  rw [cohenMacaulayWithLocallyNoetherianFibers_iff] at h ⊢
  have _ : MorphismProperty.RespectsIso (@Flat : MorphismProperty Scheme.{u}) :=
    (DCAG.Descent.flat_isLocalAtTarget_fpqc.{u}).toRespects
  refine ⟨(MorphismProperty.arrow_iso_iff (@Flat : MorphismProperty Scheme.{u}) e).mp h.1,
    fun y' ↦ ?_⟩
  exact (isCohenMacaulay_iff_of_iso (fiberIsoOfArrowIso b.hom a.hom e.symm y')).mpr (h.2 _)

/-- Let `f` be flat.  If every point of `Y` is in the image of a morphism locally of finite type
along which the base change of `f` has locally Noetherian fibres and is Cohen–Macaulay, then `f` has
these properties. -/
private lemma cohenMacaulayWithLocallyNoetherianFibers_of_forall_pullback_snd {X Y : Scheme.{u}}
    (f : X ⟶ Y) [Flat f]
    (h : ∀ y : Y, ∃ (Z : Scheme.{u}) (g : Z ⟶ Y) (_ : LocallyOfFiniteType g) (z : Z),
      g z = y ∧ cohenMacaulayWithLocallyNoetherianFibers (pullback.snd f g)) :
    cohenMacaulayWithLocallyNoetherianFibers f := by
  have hf : ∀ y : Y, IsLocallyNoetherian (f.fiber y) := fun y ↦ by
    obtain ⟨Z, g, _, z, rfl, hf', -⟩ := h y
    exact (isLocallyNoetherian_fiber_pullback_iff f g z).mpr (hf' z)
  refine ⟨hf, fun x ↦ ?_⟩
  obtain ⟨Z, g, _, z, hz, hf', hcm⟩ := h (f x)
  obtain ⟨x', hx', -⟩ :=
    Scheme.exists_preimage_of_isPullback (IsPullback.of_hasPullback f g) x z hz.symm
  simpa [hx'] using isCohenMacaulayAt_of_pullback_of_flat f g hf x' (Flat.stalkMap f _) (hcm x')

/-- Having locally Noetherian fibres and being Cohen–Macaulay is local on the target for fppf
coverings. -/
@[stacks 045V "fppf local on the target"]
public instance cohenMacaulayWithLocallyNoetherianFibers_isLocalAtTarget_fppf :
    (cohenMacaulayWithLocallyNoetherianFibers : MorphismProperty Scheme.{u}).IsLocalAtTarget
      Scheme.fppfPrecoverage := by
  refine MorphismProperty.IsLocalAtTarget.mk_of_iff fun {X Y} f R hR ↦ ?_
  obtain ⟨hcover, hprops⟩ : R ∈ Scheme.jointlySurjectivePrecoverage Y ∧
    R ∈ MorphismProperty.precoverage
      (@Flat ⊓ @LocallyOfFinitePresentation : MorphismProperty Scheme.{u}) Y := id hR
  constructor
  · rintro ⟨hf, hcm⟩ U g _ hg
    have : LocallyOfFinitePresentation g := (hprops hg).2
    exact ⟨isLocallyNoetherian_fiber_pullback f g hf,
      fun x' ↦ isCohenMacaulayAt_pullback f g hf x' (hcm (pullback.fst f g x'))⟩
  · intro h
    have : Flat f := (MorphismProperty.IsLocalAtTarget.of_le
      (P := (@Flat : MorphismProperty Scheme.{u}))
      Scheme.fppfPrecoverage_le_fpqcPrecoverage).of_forall_pullbackSnd hR
        fun hg ↦ ((cohenMacaulayWithLocallyNoetherianFibers_iff _).mp (h _ hg)).1
    refine cohenMacaulayWithLocallyNoetherianFibers_of_forall_pullback_snd f fun y ↦ ?_
    obtain ⟨Z, g, hg, z, hz⟩ := (Presieve.mem_comap_jointlySurjectivePrecoverage_iff
      (F := Scheme.forget)).mp hcover y
    have : LocallyOfFinitePresentation g := (hprops hg).2
    exact ⟨Z, g, inferInstance, z, hz, h g hg⟩

/-- The fibre of `g ≫ f` over `y` is the base change of `g` along the inclusion of the fibre of `f`.
-/
public noncomputable def fiberCompIso {U X Y : Scheme.{u}} (g : U ⟶ X) (f : X ⟶ Y) (y : Y) :
    (g ≫ f).fiber y ≅ pullback g (f.fiberι y) :=
  (pullbackRightPullbackFstIso f (Y.fromSpecResidueField y) g).symm

/-- Let `g` be syntomic.  If the fibres of `f` are locally Noetherian, then so are those of `g ≫ f`.
-/
public theorem isLocallyNoetherian_fiber_comp_of_syntomic {U X Y : Scheme.{u}} {g : U ⟶ X}
    (hg : Syntomic g) (f : X ⟶ Y) (hf : ∀ y : Y, IsLocallyNoetherian (f.fiber y)) (y : Y) :
    IsLocallyNoetherian ((g ≫ f).fiber y) := by
  have _ : LocallyOfFinitePresentation g := locallyOfFinitePresentation hg
  have _ : LocallyOfFiniteType g := inferInstance
  have _ : IsLocallyNoetherian (f.fiber y) := hf y
  have _ : IsLocallyNoetherian (pullback g (f.fiberι y)) :=
    LocallyOfFiniteType.isLocallyNoetherian (pullback.snd g (f.fiberι y))
  have _ : IsOpenImmersion (fiberCompIso g f y).hom := inferInstance
  exact isLocallyNoetherian_of_isOpenImmersion (fiberCompIso g f y).hom

/-- Let `R` be a syntomic covering of `X`.  If the fibre over `y` of `g ≫ f` is locally Noetherian
for the members `g` of `R`, then so is the fibre of `f`. -/
private lemma isLocallyNoetherian_fiber_of_forall_comp {X Y : Scheme.{u}} (f : X ⟶ Y)
    {R : Presieve X} (hR : R ∈ Scheme.precoverage (@Syntomic : MorphismProperty Scheme.{u}) X)
    (y : Y) (h : ∀ ⦃U : Scheme.{u}⦄ (g : U ⟶ X), R g → IsLocallyNoetherian ((g ≫ f).fiber y)) :
    IsLocallyNoetherian (f.fiber y) := by
  have : (Scheme.precoverage
      (@Syntomic : MorphismProperty Scheme.{u})).IsStableUnderBaseChange :=
    precoverage_isStableUnderBaseChange (@Syntomic : MorphismProperty Scheme.{u})
  have hcov : R.pullbackArrows (f.fiberι y) ∈
      Scheme.precoverage (@Syntomic : MorphismProperty Scheme.{u}) (f.fiber y) :=
    Precoverage.pullbackArrows_mem _ hR
  refine isLocallyNoetherian_isLocal_fppf.of_presieve
    (Scheme.syntomicPrecoverage_le_fppfPrecoverage _ hcov) ?_
  rintro Z p ⟨W, g, hg⟩
  have := h g hg
  exact isLocallyNoetherian_of_isOpenImmersion (fiberCompIso g f y).inv

/-- Having locally Noetherian fibres and being Cohen–Macaulay is local on the source for syntomic
coverings. -/
@[stacks 045V "syntomic local on the source"]
public instance cohenMacaulayWithLocallyNoetherianFibers_isLocalAtSource_syntomic :
    (cohenMacaulayWithLocallyNoetherianFibers : MorphismProperty Scheme.{u}).IsLocalAtSource
      (Scheme.precoverage (@Syntomic : MorphismProperty Scheme.{u})) := by
  have : MorphismProperty.IsLocalAtSource (@Flat : MorphismProperty Scheme.{u})
      (Scheme.precoverage (@Syntomic : MorphismProperty Scheme.{u})) :=
    MorphismProperty.IsLocalAtSource.of_le Scheme.syntomicPrecoverage_le_fpqcPrecoverage
  refine MorphismProperty.IsLocalAtSource.mk_of_iff fun {X Y} f R hR ↦ ?_
  obtain ⟨hcover, hprops⟩ : R ∈ Scheme.jointlySurjectivePrecoverage X ∧
    R ∈ MorphismProperty.precoverage (@Syntomic : MorphismProperty Scheme.{u}) X := id hR
  constructor
  · rintro ⟨hf, hcm⟩ U g hg
    have hsyn : Syntomic g := hprops hg
    have : LocallyOfFinitePresentation g := locallyOfFinitePresentation hsyn
    have hg' := isLocallyNoetherian_fiber_of_locallyOfFinitePresentation g
    have hgf := isLocallyNoetherian_fiber_comp_of_syntomic hsyn f hf
    exact ⟨hgf, isCohenMacaulay_comp g f hg' hf hgf (isCohenMacaulay_of_syntomic hsyn hg') hcm⟩
  · intro h
    have hf : ∀ y : Y, IsLocallyNoetherian (f.fiber y) := fun y ↦
      isLocallyNoetherian_fiber_of_forall_comp f hR y fun _ _ hg ↦ (h hg).1 y
    refine ⟨hf, fun x ↦ ?_⟩
    obtain ⟨U, g, hg, u, hu⟩ := (Presieve.mem_comap_jointlySurjectivePrecoverage_iff
      (F := Scheme.forget)).mp hcover x
    obtain ⟨hgf, hcm⟩ := h hg
    obtain rfl : g u = x := hu
    exact isCohenMacaulayAt_right_of_comp_of_flat g f hf hgf hcm (flat (hprops hg)) u

end AlgebraicGeometry

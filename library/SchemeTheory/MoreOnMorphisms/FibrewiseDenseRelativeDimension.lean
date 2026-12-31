/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Morphisms/CohenMacaulay/FibrewiseDenseRelativeDimension.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.WeaklyEtale
public import SchemeTheory.MoreOnMorphisms.CompositeFibre
public import SchemeTheory.MoreOnMorphisms.Locus
public import SchemeTheory.MoreOnMorphisms.LocusOpen
public import SchemeTheory.MorphismsOfSchemes.FibreDimension.CohenMacaulayRelativeDimension
import Preliminaries.CommutativeAlgebra.CohenMacaulay.LocusBaseChange
import Preliminaries.CommutativeAlgebra.CompleteIntersection.FieldGlobalToRingMap
import Preliminaries.CommutativeAlgebra.GeometricallyNormal.Localization
import Preliminaries.CommutativeAlgebra.GeometricallyNormal.TFAE
import Preliminaries.CommutativeAlgebra.Serre.FaithfullyFlatDescent
import Preliminaries.ModulesOnSites.OverFunctorExact
import Preliminaries.ModulesOnSites.Sheaf.PushforwardExact
import Preliminaries.MoreOnAlgebra.AscentAlongRegularRingHom
import Preliminaries.MoreOnAlgebra.Catenary.Formal
import Preliminaries.MoreOnAlgebra.CompleteIntersection.RingMap.Criteria
import Preliminaries.MoreOnAlgebra.FormalFibres.QuasiFinite
import Preliminaries.MoreOnAlgebra.FormalFibres.QuotientCompletion
import SchemeTheory.MoreOnFlatness.Devissage.Complete.Transport
import SchemeTheory.PropertiesOfSchemes.FiniteLocallyFree

/-!
# Relative dimension of a flat morphism on a fibrewise dense open

## Main results

* `AlgebraicGeometry.exists_open_relativeDimension_fiberwise_dense`: a flat morphism locally of
  finite presentation is of relative dimension `d` on opens `U d` whose union is dense in every
  fibre.
* `AlgebraicGeometry.cohenMacaulayAt_of_openImmersion_source`: the restriction of a morphism to an
  open subscheme of its source is Cohen–Macaulay where the morphism is.

## References

* [Stacks Project, Tag 054T](https://stacks.math.columbia.edu/tag/054T)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

namespace AlgebraicGeometry

/-- Let `j` be an open immersion.  If `f` is Cohen–Macaulay at `j x`, then `j ≫ f` is Cohen–Macaulay
at `x`. -/
public theorem cohenMacaulayAt_of_openImmersion_source {X Y S : Scheme.{u}}
    (j : X ⟶ Y) [IsOpenImmersion j] (f : Y ⟶ S)
    (hf : ∀ y : S, IsLocallyNoetherian (f.fiber y))
    (he : ∀ y : S, IsLocallyNoetherian ((j ≫ f).fiber y)) (x : X)
    (h : Scheme.Hom.IsCohenMacaulayAt f hf (j x)) :
    Scheme.Hom.IsCohenMacaulayAt (j ≫ f) he x :=
  (isCohenMacaulayAt_iff_of_comp_eq f (j ≫ f) j (𝟙 S) (Category.comp_id _).symm hf he x).mp h

/-- Being of relative dimension `d` is invariant under isomorphisms of the source. -/
private theorem relativeDimension_sourceIso_iff {X Y S : Scheme.{u}}
    (e : X ≅ Y) (f : Y ⟶ S) [LocallyOfFiniteType (e.hom ≫ f)]
    [LocallyOfFiniteType f] (d : ℕ) :
    RelativeDimension (e.hom ≫ f) d ↔ RelativeDimension f d := by
  rw [relativeDimension_iff, relativeDimension_iff]
  have key {A B : Type u} [TopologicalSpace A] [TopologicalSpace B] (h : A ≃ₜ B)
      (hB : Equidimensional B ∧ topologicalKrullDim B = (d : WithBot ℕ∞)) :
      Equidimensional A ∧ topologicalKrullDim A = (d : WithBot ℕ∞) :=
    ⟨.of_homeomorph h hB.1, (IsHomeomorph.topologicalKrullDim_eq _ h.isHomeomorph).trans hB.2⟩
  constructor
  · intro h s hs
    let E := fiberIsoOfSourceIso (f := f) e rfl s
    exact key E.inv.homeomorph (h s ⟨E.inv hs.some⟩)
  · intro h s hs
    let E := fiberIsoOfSourceIso (f := f) e rfl s
    exact key E.hom.homeomorph (h s ⟨E.hom hs.some⟩)

/-- The restriction of a morphism locally of finite presentation to an open subscheme of its
Cohen–Macaulay locus has Cohen–Macaulay fibres. -/
private theorem isCohenMacaulay_fiber_of_forall_isCohenMacaulayAt {X S : Scheme.{u}} (f : X ⟶ S)
    [LocallyOfFinitePresentation f] (hf : ∀ s : S, IsLocallyNoetherian (f.fiber s))
    (U : X.Opens) (hU : ∀ x : U, Scheme.Hom.IsCohenMacaulayAt f hf (U.ι x)) (s : S) :
    IsCohenMacaulay ((U.ι ≫ f).fiber s) :=
  have hg := isLocallyNoetherian_fiber_of_locallyOfFinitePresentation (U.ι ≫ f)
  ((isCohenMacaulay_iff_flat_and_fibers _ hg).mp fun x ↦
    cohenMacaulayAt_of_openImmersion_source U.ι f hf hg x (hU x)).2 s

/-- If opens of an open subscheme `C` cover `C`, then their images have union `C`. -/
private theorem iSup_ι_image_eq_of_iSup_eq_top {X : Scheme.{u}} (C : X.Opens) {ι : Type*}
    (V : ι → (C : Scheme).Opens) (hV : iSup V = ⊤) : (⨆ i, C.ι ''ᵁ V i) = C := by
  apply le_antisymm
  · exact iSup_le fun i ↦ Scheme.Opens.ι_image_le C (V i)
  · intro x hx
    let xc : (C : Scheme) := ⟨x, hx⟩
    have hxV : xc ∈ ⨆ i, V i := by
      rw [hV]
      simp
    obtain ⟨i, hi⟩ := Opens.mem_iSup.mp hxV
    exact Opens.mem_iSup.mpr
      ⟨i, (Scheme.Opens.mem_ι_image_iff (U := C) (x := xc) (V := V i)).2 hi⟩

/-- Let `f : X ⟶ S` be flat and locally of finite presentation.  Then there are opens `U d` of `X`,
for `d ≥ 0`, such that `f` is of relative dimension `d` on `U d` and the union of the `U d` is dense
in every fibre. -/
@[stacks 054T]
public theorem exists_open_relativeDimension_fiberwise_dense
    {X S : Scheme.{u}} (f : X ⟶ S) [Flat f] [LocallyOfFinitePresentation f] :
    ∃ U : ℕ → X.Opens,
      (∀ s : S, Dense ((f.fiberι s) ⁻¹' (((iSup U : X.Opens) : Set X)))) ∧
        (∀ d : ℕ, RelativeDimension ((U d).ι ≫ f) d) := by
  classical
  let hf : ∀ s : S, IsLocallyNoetherian (f.fiber s) := fun s ↦
    isLocallyNoetherian_fiber_of_locallyOfFinitePresentation f s
  let C : X.Opens :=
    ⟨{x | Scheme.Hom.IsCohenMacaulayAt f hf x}, isOpen_setOf_isCohenMacaulayAt f⟩
  let g : (C : Scheme) ⟶ S := C.ι ≫ f
  have hCM : ∀ s : S, IsCohenMacaulay (g.fiber s) :=
    isCohenMacaulay_fiber_of_forall_isCohenMacaulayAt f hf C fun x ↦ x.property
  obtain ⟨V, hVcl, hVcover, hVpair, hVdim⟩ :=
    exists_clopen_relativeDimension g hCM
  let U : ℕ → X.Opens := fun d ↦ C.ι ''ᵁ V d
  have hcoverX : (⨆ d : ℕ, U d) = C := iSup_ι_image_eq_of_iSup_eq_top C V hVcover
  refine ⟨U, ?_, ?_⟩
  · intro s
    change Dense ((f.fiberι s) ⁻¹' ((⨆ d : ℕ, U d : X.Opens) : Set X))
    rw [hcoverX]
    exact dense_cohenMacaulayAt_fiber f s
  · intro d
    let E : (V d : Scheme) ≅ (U d : Scheme) :=
      IsOpenImmersion.isoOfRangeEq ((V d).ι ≫ C.ι) (U d).ι (by
        simp [U, Set.range_comp])
    have hfac : E.hom ≫ (U d).ι = (V d).ι ≫ C.ι :=
      IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _
    have hmor : E.hom ≫ ((U d).ι ≫ f) = (V d).ι ≫ g := by
      simpa only [Category.assoc, g] using congrArg (fun k ↦ k ≫ f) hfac
    have hsource : RelativeDimension (E.hom ≫ ((U d).ι ≫ f)) d := by
      simpa only [hmor] using hVdim d
    exact (relativeDimension_sourceIso_iff E ((U d).ι ≫ f) d).mp hsource

end AlgebraicGeometry

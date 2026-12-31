/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/FilteredComplexSpectralSequence/
HypercohomologySpectralSequence.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.CategoryTheory.Functor.Derived.RightDerivedCommShift
public import Preliminaries.CohomologyOfSheaves.FilteredComplexSpectralSequence.FilteredKInjectiveResolution
public import Preliminaries.DerivedCategories.Embedding.TruncLEDegreewise
public import Preliminaries.HomologicalAlgebra.AbutsToTransport
public import Preliminaries.HomologicalAlgebra.ConvergenceNat
public import Preliminaries.HomologicalAlgebra.FilteredComplex.CanonicalTruncation
public import Preliminaries.HomologicalAlgebra.Renumbering
public import Preliminaries.ModulesOnSites.Sheaf.Abelian
public import Preliminaries.SitesAndSheaves.MorphismOfSites.MorphismDefs

/-!
# The hypercohomology spectral sequence of a complex of sheaves

Let `(X, O_X)` be a ringed space and `K` a complex of `O_X`-modules. The filtration of `K` by the
canonical truncations `F^p K = τ_{≤ -p} K` gives a spectral sequence with first page

`E_1^{p, q} = H^{p + q}(X, H^{-p}(K)[p]) = H^{2p + q}(X, H^{-p}(K))`.

With `p = -j` and `q = i + 2j` it becomes a spectral sequence that starts at the second page

`E_2^{i, j} = H^i(X, H^j(K))`, with `d_r` of bidegree `(r, -r + 1)`.

## Main definitions

* `DCAG.Cohomology.FilteredComplex.globalSectionsSpectralSequence`: the spectral sequence of the
  global sections of a filtered complex.
* `DCAG.Cohomology.FilteredComplex.CanonicalTruncationSpectralSequence`: the filtration of a complex
  by its canonical truncations, a filtered injective resolution of it, and the first page and the
  convergence of the spectral sequence.
* `DCAG.Cohomology.FilteredComplex.HypercohomologySpectralSequence`: a complex that represents an
  object of the derived category and its spectral sequence, numbered from the second page.
* `DCAG.Cohomology.FilteredComplex.hypercohomologySpectralSequence`: the hypercohomology spectral
  sequence of an object.

## Main results

* `DCAG.Cohomology.FilteredComplex.exists_canonicalTruncationSpectralSequence`: the spectral
  sequence of the canonical truncations exists for every complex.
* `DCAG.Cohomology.FilteredComplex.hypercohomologySpectralSequence_e₂`: the second page of the
  hypercohomology spectral sequence.

## Implementation notes

The convergence is stated for the numbering from the first page, where the filtration of `H^n(X, K)`
is indexed by `p`. In the numbering from the second page it is indexed by `i = p + n`.

## References

* [Stacks Project, Tag 0BKM](https://stacks.math.columbia.edu/tag/0BKM)
* [Stacks Project, Tag 0BKK](https://stacks.math.columbia.edu/tag/0BKK)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite Pretriangulated
open TopologicalSpace
open RingedSpaceModuleAdjunction
open DCAG.Cohomology.HypercohomologyEdge.HomologyComparison

universe u

namespace DCAG.Cohomology.FilteredComplex

attribute [local instance] HasDerivedCategory.standard

/-- The spectral sequence of the global sections of a filtered complex of modules. It is reducible
since it only abbreviates the value of a functor. -/
abbrev globalSectionsSpectralSequence (X : RingedSpace.{u, u})
    (J : CochainComplex.Filtered (SheafOfModules.{u} (structureSheafRing X))) :
    CohomologicalSpectralSequence (ModuleCat.{u} ((structureSheafRing X).obj.obj (op ⊤))) 0 :=
  CochainComplex.Filtered.spectralSequenceFunctor.obj (globalSectionsFilteredComplex X J)

/-- The spectral sequence of a complex `K` filtered by its canonical truncations
`F^p K = τ_{≤ -p} K`: a filtered injective resolution, the two forms of the first page, and the
convergence of [Stacks, Tag 0BKK]. -/
structure CanonicalTruncationSpectralSequence (X : RingedSpace.{u, u})
    (K : CochainComplex (SheafOfModules.{u} (structureSheafRing X)) ℤ) where
  /-- A derived global-sections functor used to compute hypercohomology. -/
  RΓ : DerivedCategory (SheafOfModules.{u} (structureSheafRing X)) ⥤
    DerivedCategory (ModuleCat.{u} ((structureSheafRing X).obj.obj (op ⊤)))
  /-- The comparison from underived to derived global sections. -/
  α : homotopySections (structureSheafRing X) (⊤ : Opens X.carrier) ⟶ DerivedCategory.Qh ⋙ RΓ
  /-- The chosen functor really is the right-derived global-sections functor. -/
  isRightDerived : RΓ.IsRightDerivedFunctor α
    (HomotopyCategory.quasiIso (SheafOfModules.{u} (structureSheafRing X)) (ComplexShape.up ℤ))
  /-- The complex equipped with its canonical truncation filtration. -/
  filtered : CochainComplex.Filtered (SheafOfModules.{u} (structureSheafRing X))
  /-- The underlying complex of the filtration is the given complex. -/
  underlyingIso : filtered.X ≅ K
  /-- The `p`-th filtration step is `τ_{≤ -p}K^•`. -/
  stepIso (p : ℤ) : filtered.filtration.obj (op p) ≅ K.truncLE (-p)
  /-- The step identifications commute with the inclusions into `K^•`. -/
  stepIso_hom_comp (p : ℤ) :
    (stepIso p).hom ≫ K.ιTruncLE (-p) =
      filtered.filtration.ι.app (op p) ≫ underlyingIso.hom
  /-- The `p`-th graded piece represents `H^{-p}(K^•)[p]`. -/
  gradedPieceIso (p : ℤ) :
    DerivedCategory.Q.obj ((FilteredObject.gr p).obj filtered) ≅
      ((DerivedCategory.singleFunctor (SheafOfModules.{u} (structureSheafRing X)) 0).obj
        ((DerivedCategory.homologyFunctor (SheafOfModules.{u} (structureSheafRing X)) (-p)).obj
          (DerivedCategory.Q.obj K)))⟦p⟧
  /-- A filtered complex of injectives, the target of a filtered quasi-isomorphism from
  `filtered`. -/
  injectiveReplacement : CochainComplex.Filtered (SheafOfModules.{u} (structureSheafRing X))
  /-- The filtered quasi-isomorphism to the injective replacement. -/
  replacementMap : filtered ⟶ injectiveReplacement
  /-- The underlying replacement map is a quasi-isomorphism. -/
  replacementMap_quasiIso : QuasiIso replacementMap.hom
  /-- Every filtration step is replaced quasi-isomorphically. -/
  replacementMap_step_quasiIso (p : ℤ) : QuasiIso (replacementMap.natTrans.app (op p))
  /-- Every associated graded piece is replaced quasi-isomorphically. -/
  replacementMap_gr_quasiIso (p : ℤ) : QuasiIso ((FilteredObject.gr p).map replacementMap)
  /-- The replacement is termwise injective. -/
  injective_terms (n : ℤ) : Injective (injectiveReplacement.X.X n)
  /-- Every filtration step of the replacement is termwise injective. -/
  injective_step_terms (p n : ℤ) : Injective ((injectiveReplacement.filtration.obj (op p)).X n)
  /-- Every graded piece of the replacement is termwise injective. -/
  injective_gr_terms (p n : ℤ) :
    Injective (((FilteredObject.gr p).obj injectiveReplacement).X n)
  /-- The first page is the hypercohomology of the graded pieces. -/
  e₁IsoGraded (p q : ℤ) : Nonempty
    (((globalSectionsSpectralSequence X injectiveReplacement).page 1 (by lia)).X (p, q) ≅
      hypercohomology X RΓ ((FilteredObject.gr p).obj filtered) (p + q))
  /-- Equivalently, `E_1^{p, q}` is the degree `2p + q` cohomology of the degree `-p` cohomology
  object of `K^•`. -/
  e₁Iso (p q : ℤ) : Nonempty
    (((globalSectionsSpectralSequence X injectiveReplacement).page 1 (by lia)).X (p, q) ≅
      (DerivedCategory.homologyFunctor
        (ModuleCat.{u} ((structureSheafRing X).obj.obj (op ⊤))) (2 * p + q)).obj
          (RΓ.obj ((DerivedCategory.singleFunctor (SheafOfModules.{u} (structureSheafRing X)) 0).obj
            ((DerivedCategory.homologyFunctor (SheafOfModules.{u} (structureSheafRing X)) (-p)).obj
              (DerivedCategory.Q.obj K)))))
  /-- The spectral sequence is bounded and converges to the hypercohomology of `K` if, in each
  degree `n`, the hypercohomology of `F^p` vanishes for large `p` and maps isomorphically to that of
  `K` for small `p` ([Stacks, Tag 0BKK]). -/
  convergence :
    (∀ n : ℤ, ∃ p₀ : ℤ, ∀ p : ℤ, p₀ ≤ p →
      IsZero (hypercohomology X RΓ (filtered.filtration.obj (op p)) n)) →
    (∀ n : ℤ, ∃ p₁ : ℤ, ∀ p : ℤ, p ≤ p₁ →
      IsIso (hypercohomologyMap X RΓ (filtered.filtration.ι.app (op p)) n)) →
    (∀ n : ℤ, {p : ℤ | ¬ IsZero
      (((globalSectionsSpectralSequence X injectiveReplacement).page 1
        (by lia)).X (p, n - p))}.Finite) ∧
      ∃ (F : ∀ n : ℤ, ℤ → Subobject (hypercohomology X RΓ filtered.X n))
        (hF : ∀ n : ℤ, Antitone (F n)),
        (∀ n p : ℤ, F n p = imageSubobject
          (hypercohomologyMap X RΓ (filtered.filtration.ι.app (op p)) n)) ∧
        (∀ n : ℤ, ∃ a b : ℤ, a ≤ b ∧ F n a = ⊤ ∧ F n b = ⊥) ∧
        (∀ p q : ℤ,
          (globalSectionsSpectralSequence X injectiveReplacement).HasPageInfinityAt (p, q)) ∧
        ∀ p q : ℤ, Nonempty
          ((globalSectionsSpectralSequence X injectiveReplacement).pageInfinity (p, q) ≅
            cokernel (Subobject.ofLE (F (p + q) (p + 1)) (F (p + q) p)
              (hF (p + q) (by lia))))

/-- The spectral sequence of the global sections of the filtered injective resolution. It is
reducible since it only abbreviates `globalSectionsSpectralSequence`. -/
abbrev CanonicalTruncationSpectralSequence.spectralSequence
    {X : RingedSpace.{u, u}} {K : CochainComplex (SheafOfModules.{u} (structureSheafRing X)) ℤ}
    (S : CanonicalTruncationSpectralSequence X K) :
    CohomologicalSpectralSequence (ModuleCat.{u} ((structureSheafRing X).obj.obj (op ⊤))) 0 :=
  globalSectionsSpectralSequence X S.injectiveReplacement

/-- The hypercohomology of the graded pieces of the filtration by the canonical truncations is the
cohomology of the cohomology sheaves: `H^{p + q}(X, H^{-p}(K)[p]) ≅ H^{2p + q}(X, H^{-p}(K))`. -/
private def hypercohomologyGradedPieceIso (X : RingedSpace.{u, u})
    (K : CochainComplex (SheafOfModules.{u} (structureSheafRing X)) ℤ)
    (RΓ : DerivedCategory (SheafOfModules.{u} (structureSheafRing X)) ⥤
      DerivedCategory (ModuleCat.{u} ((structureSheafRing X).obj.obj (op ⊤))))
    (α : homotopySections (structureSheafRing X) (⊤ : Opens X.carrier) ⟶ DerivedCategory.Qh ⋙ RΓ)
    [RΓ.IsRightDerivedFunctor α
      (HomotopyCategory.quasiIso (SheafOfModules.{u} (structureSheafRing X)) (ComplexShape.up ℤ))]
    (p q : ℤ) :
    hypercohomology X RΓ
        ((FilteredObject.gr p).obj (CochainComplex.canonicalTruncationFiltration K)) (p + q) ≅
      (DerivedCategory.homologyFunctor
        (ModuleCat.{u} ((structureSheafRing X).obj.obj (op ⊤))) (2 * p + q)).obj
          (RΓ.obj ((DerivedCategory.singleFunctor (SheafOfModules.{u} (structureSheafRing X)) 0).obj
            ((DerivedCategory.homologyFunctor (SheafOfModules.{u} (structureSheafRing X)) (-p)).obj
              (DerivedCategory.Q.obj K)))) :=
  letI : RΓ.CommShift ℤ := Functor.IsRightDerivedFunctor.commShift RΓ α
    (HomotopyCategory.quasiIso (SheafOfModules.{u} (structureSheafRing X)) (ComplexShape.up ℤ)) ℤ
  (DerivedCategory.homologyFunctor _ (p + q)).mapIso
      (RΓ.mapIso (CochainComplex.canonicalGradedPieceIso K p (-p) rfl) ≪≫
        (RΓ.commShiftIso p).app _) ≪≫
    ((DerivedCategory.homologyFunctor _ 0).shiftIso p (p + q) (2 * p + q) (by lia)).app _

/-- For every complex `K` of modules on a ringed space the filtration by the canonical truncations
gives a spectral sequence with `E_1^{p, q} = H^{p + q}(X, H^{-p}(K)[p]) = H^{2p + q}(X, H^{-p}(K))`
([Stacks, Tag 0BKM]). -/
@[stacks 0BKM "truncation_e1_page"]
theorem exists_canonicalTruncationSpectralSequence (X : RingedSpace.{u, u})
    (K : CochainComplex (SheafOfModules.{u} (structureSheafRing X)) ℤ) :
    Nonempty (CanonicalTruncationSpectralSequence X K) := by
  let F := CochainComplex.canonicalTruncationFiltration K
  obtain ⟨R, hinj, hinjgr⟩ := exists_filteredKInjectiveResolution X F
  let RΓ := derivedSections (structureSheafRing X) (⊤ : Opens X.carrier)
  let α := (homotopySections (structureSheafRing X) (⊤ : Opens X.carrier)).totalRightDerivedUnit
    DerivedCategory.Qh
    (HomotopyCategory.quasiIso (SheafOfModules.{u} (structureSheafRing X)) (ComplexShape.up ℤ))
  exact ⟨{
    RΓ := RΓ
    α := α
    isRightDerived := inferInstance
    filtered := F
    underlyingIso := Iso.refl _
    stepIso := fun _ ↦ Iso.refl _
    stepIso_hom_comp := fun p ↦ (Category.id_comp (K.ιTruncLE (-p))).trans (Category.comp_id _).symm
    gradedPieceIso := fun p ↦ CochainComplex.canonicalGradedPieceIso K p (-p) rfl
    injectiveReplacement := R.obj
    replacementMap := R.map
    replacementMap_quasiIso := R.quasiIso
    replacementMap_step_quasiIso := R.quasiIso_step
    replacementMap_gr_quasiIso := R.quasiIso_gr
    injective_terms := hinj
    injective_step_terms := R.injective_step
    injective_gr_terms := hinjgr
    e₁IsoGraded := R.nonempty_firstPageIso RΓ α
    e₁Iso := fun p q ↦ (R.nonempty_firstPageIso RΓ α p q).map
      (· ≪≫ hypercohomologyGradedPieceIso X K RΓ α p q)
    convergence := R.converges RΓ α }⟩

/-- A complex that represents an object `K` of the derived category, with the spectral sequence of
its canonical truncations. -/
structure HypercohomologySpectralSequence (X : RingedSpace.{u, u})
    (K : DerivedCategory (SheafOfModules.{u} (structureSheafRing X))) where
  /-- A complex of module sheaves representing `K`. -/
  representative : CochainComplex (SheafOfModules.{u} (structureSheafRing X)) ℤ
  /-- Its identification with `K` in the derived category. -/
  representativeIso : DerivedCategory.Q.obj representative ≅ K
  /-- The canonical truncation spectral sequence of the representative. -/
  truncation : CanonicalTruncationSpectralSequence X representative

/-- The hypercohomology spectral sequence. Its pages start at two, and the bidegree `(i, j)` is the
bidegree `(-j, i + 2j)` of the spectral sequence of the canonical truncations. It is reducible since
it only abbreviates a change of numbering. -/
abbrev HypercohomologySpectralSequence.spectralSequence {X : RingedSpace.{u, u}}
    {K : DerivedCategory (SheafOfModules.{u} (structureSheafRing X))}
    (S : HypercohomologySpectralSequence X K) :
    CohomologicalSpectralSequence (ModuleCat.{u} ((structureSheafRing X).obj.obj (op ⊤))) 2 :=
  SpectralSequence.truncationRenumber
    (SpectralSequence.shiftStart (r₁ := 1) S.truncation.spectralSequence (by lia))

/-- The hypercohomology spectral sequence of an object of the derived category of modules on a
ringed space ([Stacks, Tag 0BKM]). -/
@[stacks 0BKM "hypercohomology_e2_page"]
def hypercohomologySpectralSequence (X : RingedSpace.{u, u})
    (K : DerivedCategory (SheafOfModules.{u} (structureSheafRing X))) :
    HypercohomologySpectralSequence X K :=
  ⟨DerivedCategory.Q.objPreimage K, DerivedCategory.Q.objObjPreimageIso K,
    Classical.choice (exists_canonicalTruncationSpectralSequence X
      (DerivedCategory.Q.objPreimage K))⟩

/-- The second page of the hypercohomology spectral sequence is `E_2^{i, j} = H^i(X, H^j(K))`
([Stacks, Tag 0BKM]). -/
@[stacks 0BKM "hypercohomology_e2_page"]
theorem hypercohomologySpectralSequence_e₂ (X : RingedSpace.{u, u})
    (K : DerivedCategory (SheafOfModules.{u} (structureSheafRing X))) (i j : ℤ) :
    Nonempty (((hypercohomologySpectralSequence X K).spectralSequence.page 2).X (i, j) ≅
      (DerivedCategory.homologyFunctor
          (ModuleCat.{u} ((structureSheafRing X).obj.obj (op ⊤))) i).obj
        ((hypercohomologySpectralSequence X K).truncation.RΓ.obj
          ((DerivedCategory.singleFunctor (SheafOfModules.{u} (structureSheafRing X)) 0).obj
            ((DerivedCategory.homologyFunctor
              (SheafOfModules.{u} (structureSheafRing X)) j).obj K)))) := by
  let S := hypercohomologySpectralSequence X K
  let eH := (DerivedCategory.homologyFunctor
      (ModuleCat.{u} ((structureSheafRing X).obj.obj (op ⊤))) (2 * -j + (i + 2 * j))).mapIso
    (S.truncation.RΓ.mapIso
      ((DerivedCategory.singleFunctor (SheafOfModules.{u} (structureSheafRing X)) 0).mapIso
        ((DerivedCategory.homologyFunctor
          (SheafOfModules.{u} (structureSheafRing X)) (- -j)).mapIso S.representativeIso)))
  obtain ⟨e₁⟩ := S.truncation.e₁Iso (-j) (i + 2 * j)
  exact ⟨by simpa [S, HypercohomologySpectralSequence.spectralSequence,
    SpectralSequence.truncationRenumber, SpectralSequence.shiftStart,
    show (SpectralSequence.truncationRenumberingEmbedding 2).f (i, j) = (-j, i + 2 * j) from rfl,
    show 2 * -j + (i + 2 * j) = i by lia, show - -j = j by lia] using e₁ ≪≫ eH⟩

end DCAG.Cohomology.FilteredComplex

end

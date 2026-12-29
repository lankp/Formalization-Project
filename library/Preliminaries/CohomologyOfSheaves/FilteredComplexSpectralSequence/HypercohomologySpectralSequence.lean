/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/FilteredComplexSpectralSequence/HypercohomologySpectralSequence.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.Functor.Derived.RightDerivedCommShift
public import Preliminaries.CohomologyOfSheaves.FilteredComplexSpectralSequence.FilteredKInjectiveResolution
public import Preliminaries.HomologicalAlgebra.AbutsToTransport
public import Preliminaries.HomologicalAlgebra.FilteredComplex.CanonicalTruncation
public import Preliminaries.HomologicalAlgebra.Renumbering
import Preliminaries.Tags.EgaSgaAttribute

/-!
# The hypercohomology spectral sequence of a complex of module sheaves

Let `(X, O_X)` be a ringed space. Filtering a complex `K^•` of `O_X`-modules by its canonical
truncations, `F^pK^• = τ_{≤ -p}K^•`, and feeding that filtered complex to the spectral sequence of
a filtered complex gives a cohomological spectral sequence with
```
E_1^{p, q} = H^{p + q}(X, H^{-p}(K^•)[p]) = H^{2p + q}(X, H^{-p}(K^•)).
```
Renumbering by `p = -j`, `q = i + 2j` turns it into a spectral sequence starting at page two whose
differentials have bidegree `(r, -r + 1)` and whose second page is
```
E_2^{i, j} = H^i(X, H^j(K)).
```

## Main definitions

* `DCAG.Cohomology.FilteredComplex.globalSectionsSpectralSequence`: the filtered-complex
  spectral sequence of the complex of global sections of a filtered complex of module sheaves.
* `DCAG.Cohomology.FilteredComplex.CanonicalTruncationSpectralSequence`: the canonical
  truncation filtration of a complex of module sheaves together with its filtered K-injective
  replacement, the two descriptions of the first page of the resulting spectral sequence, and the
  convergence statement inherited from [Stacks, Tag 0BKK].
* `DCAG.Cohomology.FilteredComplex.HypercohomologySpectralSequence`: a representative of an
  object of the derived category together with its canonical truncation spectral sequence,
  renumbered to start at page two.
* `DCAG.Cohomology.FilteredComplex.hypercohomologySpectralSequence`: the canonical such datum.

## Main results

* `DCAG.Cohomology.FilteredComplex.exists_canonicalTruncationSpectralSequence`: the canonical
  truncation spectral sequence exists for every complex of module sheaves.
* `DCAG.Cohomology.FilteredComplex.hypercohomologySpectralSequence_e₂`: the second page of the
  renumbered spectral sequence is the hypercohomology of the cohomology objects of `K`.

## Implementation notes

The equalities of the source are recorded as isomorphisms of modules, and the spectral sequence is
not an arbitrary one with the given first page: it is identified, on every page, with the
filtered-complex spectral sequence of the global sections of the filtered K-injective replacement
occurring in [Stacks, Tag 0BKK].

The first-page identification is recorded twice, once against the hypercohomology of the graded
piece and once, after the truncation triangle and the shift convention, against the degree
`2p + q` cohomology of the degree `-p` cohomology object; both are needed by consumers.

The boundedness and convergence conclusion of [Stacks, Tag 0BKK] is about the *un-renumbered*
sequence: it is the `convergence` field of `CanonicalTruncationSpectralSequence`, and the
filtration it produces is indexed by the first coordinate `p` of the old bidegree. The closing
clause of [Stacks, Tag 0BKM] asserts it of the renumbered `E₂` sequence instead, where the
filtration of `H^n` is indexed by `i = p + n`. The two are related by
`CategoryTheory.SpectralSequence.AbutsTo.truncationRenumberRestrictPages` and
`CategoryTheory.SpectralSequence.truncationRenumber_finite_not_isZero_page_two`
(`StacksFrontier/Algebra/Homology/SpectralSequence/`), which transport abutment and degreewise
boundedness along the bidegree bijection; total degree is preserved, so the abutment family is
unchanged and only the filtration index is translated.

## References

* [Stacks Project, Tag 0BKM](https://stacks.math.columbia.edu/tag/0BKM)
* [Stacks Project, Tag 0BKK](https://stacks.math.columbia.edu/tag/0BKK)
* [Stacks Project, Tag 0BKL](https://stacks.math.columbia.edu/tag/0BKL)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite Pretriangulated
open TopologicalSpace
open RingedSpaceModuleAdjunction
open DCAG.Cohomology.HypercohomologyEdge.HomologyComparison

universe u

namespace DCAG.Cohomology.FilteredComplex

attribute [local instance] HasDerivedCategory.standard

/-- The filtered-complex spectral sequence of the complex of global sections of a filtered
complex of module sheaves on a ringed space. -/
abbrev globalSectionsSpectralSequence (X : RingedSpace.{u, u})
    (J : CochainComplex.Filtered (SheafOfModules.{u} (structureSheafRing X))) :
    CohomologicalSpectralSequence (ModuleCat.{u} ((structureSheafRing X).obj.obj (op ⊤))) 0 :=
  CochainComplex.Filtered.spectralSequenceFunctor.obj (globalSectionsFilteredComplex X J)

/-- **The spectral sequence of the canonical truncation filtration** `F^pK^• = τ_{≤ -p}K^•` of a
complex of module sheaves, together with the filtered K-injective replacement computing it, the
two standard descriptions of its first page, and the convergence statement of
[Stacks, Tag 0BKK]. -/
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
  /-- A filtered injective replacement, as in [Stacks, Tag 0BKK]. -/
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
    (((globalSectionsSpectralSequence X injectiveReplacement).page 1 (by omega)).X (p, q) ≅
      hypercohomology X RΓ ((FilteredObject.gr p).obj filtered) (p + q))
  /-- Equivalently, `E_1^{p, q}` is the degree `2p + q` cohomology of the degree `-p` cohomology
  object of `K^•`. -/
  e₁Iso (p q : ℤ) : Nonempty
    (((globalSectionsSpectralSequence X injectiveReplacement).page 1 (by omega)).X (p, q) ≅
      (DerivedCategory.homologyFunctor
        (ModuleCat.{u} ((structureSheafRing X).obj.obj (op ⊤))) (2 * p + q)).obj
          (RΓ.obj ((DerivedCategory.singleFunctor (SheafOfModules.{u} (structureSheafRing X)) 0).obj
            ((DerivedCategory.homologyFunctor (SheafOfModules.{u} (structureSheafRing X)) (-p)).obj
              (DerivedCategory.Q.obj K)))))
  /-- The boundedness and convergence conclusion of [Stacks, Tag 0BKK], available whenever its
  two filtration hypotheses hold. -/
  convergence :
    (∀ n : ℤ, ∃ p₀ : ℤ, ∀ p : ℤ, p₀ ≤ p →
      IsZero (hypercohomology X RΓ (filtered.filtration.obj (op p)) n)) →
    (∀ n : ℤ, ∃ p₁ : ℤ, ∀ p : ℤ, p ≤ p₁ →
      IsIso (hypercohomologyMap X RΓ (filtered.filtration.ι.app (op p)) n)) →
    (∀ n : ℤ, {p : ℤ | ¬ IsZero
      (((globalSectionsSpectralSequence X injectiveReplacement).page 1
        (by omega)).X (p, n - p))}.Finite) ∧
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
              (hF (p + q) (by omega))))

/-- The spectral sequence of a canonical-truncation package: the filtered-complex spectral
sequence of the global sections of its filtered K-injective replacement. -/
abbrev CanonicalTruncationSpectralSequence.spectralSequence
    {X : RingedSpace.{u, u}} {K : CochainComplex (SheafOfModules.{u} (structureSheafRing X)) ℤ}
    (S : CanonicalTruncationSpectralSequence X K) :
    CohomologicalSpectralSequence (ModuleCat.{u} ((structureSheafRing X).obj.obj (op ⊤))) 0 :=
  globalSectionsSpectralSequence X S.injectiveReplacement

/-- **Stacks 0BKM.** For every complex of modules on a ringed space, the canonical truncation
filtration gives a spectral sequence with
`E_1^{p, q} = H^{p + q}(X, H^{-p}(K^•)[p]) = H^{2p + q}(X, H^{-p}(K^•))`. -/
@[stacks 0BKM "truncation_e1_page"]
theorem exists_canonicalTruncationSpectralSequence (X : RingedSpace.{u, u})
    (K : CochainComplex (SheafOfModules.{u} (structureSheafRing X)) ℤ) :
    Nonempty (CanonicalTruncationSpectralSequence X K) := by
  let F := CochainComplex.canonicalTruncationFiltration K
  obtain ⟨RΓ, α, hR, hrest⟩ := exists_spectralSequence_of_filteredComplex X F
  obtain ⟨J, j, hj, hjstep, hjgr, hinj, hinjstep, hinjgr, hrest⟩ := hrest
  obtain ⟨E, F₀, Z, D, hF, hZ, hD, hrest⟩ := hrest
  obtain ⟨he, hfirst, hconv⟩ := hrest
  obtain ⟨e, -⟩ := he
  have hcycles : ∀ r p n : ℤ,
      FilteredComplexSpectralSequence.cycles (globalSectionsFilteredComplex X J).X
        (CochainComplex.filtrationSubobject (globalSectionsFilteredComplex X J)) r p n =
        Z r p n := by
    intro r p n
    simp only [FilteredComplexSpectralSequence.cycles, CochainComplex.filtrationSubobject]
    rw [← hF p n, ← hF (p + r) (n + 1), ← hZ r p n]
  have hboundaries : ∀ r p n : ℤ,
      FilteredComplexSpectralSequence.boundaries (globalSectionsFilteredComplex X J).X
        (CochainComplex.filtrationSubobject (globalSectionsFilteredComplex X J)) r p n =
        D r p n := by
    intro r p n
    rw [FilteredComplexSpectralSequence.boundaries, hD r p n,
      hcycles (r - 1) (p + 1) n, hcycles (r - 1) (p - r + 1) (n - 1)]
  have hpage (r p q : ℤ) (hr : 0 ≤ r) :
      ((globalSectionsSpectralSequence X J).page r hr).X (p, q) ≅ (E.page r hr).X (p, q) := by
    have eJ' : FilteredComplexSpectralSequence.pageObj (globalSectionsFilteredComplex X J).X
        (CochainComplex.filtrationSubobject (globalSectionsFilteredComplex X J)) r p (p + q) ≅
        cokernel (Subobject.ofLE (D r p (p + q) ⊓ Z r p (p + q)) (Z r p (p + q))
          inf_le_right) := by
      change cokernel (Subobject.ofLE
        (FilteredComplexSpectralSequence.boundaries (globalSectionsFilteredComplex X J).X
            (CochainComplex.filtrationSubobject (globalSectionsFilteredComplex X J))
            r p (p + q) ⊓
          FilteredComplexSpectralSequence.cycles (globalSectionsFilteredComplex X J).X
            (CochainComplex.filtrationSubobject (globalSectionsFilteredComplex X J))
            r p (p + q))
        (FilteredComplexSpectralSequence.cycles (globalSectionsFilteredComplex X J).X
          (CochainComplex.filtrationSubobject (globalSectionsFilteredComplex X J))
          r p (p + q)) inf_le_right) ≅ _
      rw [hboundaries r p (p + q), hcycles r p (p + q)]
    exact CochainComplex.Filtered.pageIso (globalSectionsFilteredComplex X J) r p q hr ≪≫
      eJ' ≪≫ (e r p q (p + q) hr rfl).symm
  have hFirst (p q : ℤ) : Nonempty
      (((globalSectionsSpectralSequence X J).page 1 (by omega)).X (p, q) ≅
        hypercohomology X RΓ ((FilteredObject.gr p).obj F) (p + q)) := by
    obtain ⟨eH⟩ := hfirst p q
    exact ⟨hpage 1 p q (by omega) ≪≫ eH⟩
  refine ⟨{
    RΓ := RΓ
    α := α
    isRightDerived := hR
    filtered := F
    underlyingIso := Iso.refl _
    stepIso := fun _ => Iso.refl _
    stepIso_hom_comp := fun p => by
      change 𝟙 (K.truncLE (-p)) ≫ K.ιTruncLE (-p) = K.ιTruncLE (-p) ≫ 𝟙 K
      simp
    gradedPieceIso := fun p => CochainComplex.canonicalGradedPieceIso K p (-p) rfl
    injectiveReplacement := J
    replacementMap := j
    replacementMap_quasiIso := hj
    replacementMap_step_quasiIso := hjstep
    replacementMap_gr_quasiIso := hjgr
    injective_terms := hinj
    injective_step_terms := hinjstep
    injective_gr_terms := hinjgr
    e₁IsoGraded := hFirst
    e₁Iso := fun p q => by
      obtain ⟨eGraded⟩ := hFirst p q
      have : RΓ.CommShift ℤ :=
        Functor.IsRightDerivedFunctor.commShift RΓ α
          (HomotopyCategory.quasiIso (SheafOfModules.{u} (structureSheafRing X))
            (ComplexShape.up ℤ)) ℤ
      exact ⟨eGraded ≪≫
        (DerivedCategory.homologyFunctor
            (ModuleCat.{u} ((structureSheafRing X).obj.obj (op ⊤))) (p + q)).mapIso
          (RΓ.mapIso (CochainComplex.canonicalGradedPieceIso K p (-p) rfl)) ≪≫
        (DerivedCategory.homologyFunctor
            (ModuleCat.{u} ((structureSheafRing X).obj.obj (op ⊤))) (p + q)).mapIso
          ((RΓ.commShiftIso p).app _) ≪≫
        ((DerivedCategory.homologyFunctor
            (ModuleCat.{u} ((structureSheafRing X).obj.obj (op ⊤))) 0).shiftIso p (p + q)
          (2 * p + q) (by omega)).app _⟩
    convergence := by
      intro hzero hiso
      obtain ⟨hfin, F', hanti, hF', hfinite, hstable, hEinf⟩ := hconv hzero hiso
      have hfin' : ∀ n : ℤ, {p : ℤ | ¬ IsZero
          (((globalSectionsSpectralSequence X J).page 1 (by omega)).X (p, n - p))}.Finite := by
        intro n
        refine (hfin n).subset fun p hp hz => ?_
        exact hp (IsZero.of_iso hz (hpage 1 p (n - p) (by omega)))
      refine ⟨hfin', F', hanti, hF', hfinite,
        fun p q => SpectralSequence.hasPageInfinityAt_of_finite_page _ 1 (by omega) hfin'
          (p, q), ?_⟩
      intro p q
      obtain ⟨einf⟩ := hEinf p q
      have : E.HasPageInfinityAt (p, q) := hstable p q
      have : (globalSectionsSpectralSequence X J).HasPageInfinityAt (p, q) :=
        SpectralSequence.hasPageInfinityAt_of_finite_page _ 1 (by omega) hfin' (p, q)
      set r := max (E.rMin (p, q)) ((globalSectionsSpectralSequence X J).rMin (p, q)) with hrdef
      have hrE : E.rMin (p, q) ≤ r := le_max_left _ _
      have hrE' : (globalSectionsSpectralSequence X J).rMin (p, q) ≤ r := le_max_right _ _
      have : E.HasEdgeMonoAtFrom (p, q) r := ⟨(E.rToMin_LE_rMin (p, q)).trans hrE⟩
      have : E.HasEdgeEpiAtFrom (p, q) r := ⟨(E.rFromMin_LE_rMin (p, q)).trans hrE⟩
      have : (globalSectionsSpectralSequence X J).HasEdgeMonoAtFrom (p, q) r :=
        ⟨((globalSectionsSpectralSequence X J).rToMin_LE_rMin (p, q)).trans hrE'⟩
      have : (globalSectionsSpectralSequence X J).HasEdgeEpiAtFrom (p, q) r :=
        ⟨((globalSectionsSpectralSequence X J).rFromMin_LE_rMin (p, q)).trans hrE'⟩
      exact ⟨(globalSectionsSpectralSequence X J).pageInfinityIso (p, q) r ≪≫
        hpage r p q ((globalSectionsSpectralSequence X J).le₀_of_hasEdgeEpiAtFrom (p, q) r) ≪≫
        (E.pageInfinityIso (p, q) r).symm ≪≫ einf⟩ }⟩

/-- **The hypercohomology spectral sequence of an object of the derived category**: a
representative of `K`, its identification with `K`, and the canonical truncation spectral
sequence of that representative. -/
structure HypercohomologySpectralSequence (X : RingedSpace.{u, u})
    (K : DerivedCategory (SheafOfModules.{u} (structureSheafRing X))) where
  /-- A complex of module sheaves representing `K`. -/
  representative : CochainComplex (SheafOfModules.{u} (structureSheafRing X)) ℤ
  /-- Its identification with `K` in the derived category. -/
  representativeIso : DerivedCategory.Q.obj representative ≅ K
  /-- The canonical truncation spectral sequence of the representative. -/
  truncation : CanonicalTruncationSpectralSequence X representative

/-- The underlying spectral sequence: its pages start at two and its differentials have bidegree
`(r, -r + 1)`, the new bidegree `(i, j)` being the old bidegree `(-j, i + 2j)`. -/
abbrev HypercohomologySpectralSequence.spectralSequence {X : RingedSpace.{u, u}}
    {K : DerivedCategory (SheafOfModules.{u} (structureSheafRing X))}
    (S : HypercohomologySpectralSequence X K) :
    CohomologicalSpectralSequence (ModuleCat.{u} ((structureSheafRing X).obj.obj (op ⊤))) 2 :=
  SpectralSequence.truncationRenumber
    (SpectralSequence.restrictPages S.truncation.spectralSequence 1 (by omega))

/-- **Stacks 0BKM.** The hypercohomology spectral sequence of an object of the derived category
of module sheaves on a ringed space: take a representative, filter it by its canonical
truncations, apply derived global sections, and renumber the resulting spectral sequence. -/
@[stacks 0BKM "hypercohomology_e2_page"]
def hypercohomologySpectralSequence (X : RingedSpace.{u, u})
    (K : DerivedCategory (SheafOfModules.{u} (structureSheafRing X))) :
    HypercohomologySpectralSequence X K :=
  ⟨DerivedCategory.Q.objPreimage K, DerivedCategory.Q.objObjPreimageIso K,
    Classical.choice (exists_canonicalTruncationSpectralSequence X
      (DerivedCategory.Q.objPreimage K))⟩

/-- **Stacks 0BKM.** The second page of the hypercohomology spectral sequence is the
hypercohomology of the cohomology objects of `K`: `E_2^{i, j} = H^i(X, H^j(K))`. -/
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
    SpectralSequence.truncationRenumber, SpectralSequence.restrictPages,
    show (SpectralSequence.truncationRenumberingEmbedding 2).f (i, j) = (-j, i + 2 * j) from rfl,
    show 2 * -j + (i + 2 * j) = i by omega, show - -j = j by omega] using e₁ ≪≫ eH⟩

end DCAG.Cohomology.FilteredComplex

end

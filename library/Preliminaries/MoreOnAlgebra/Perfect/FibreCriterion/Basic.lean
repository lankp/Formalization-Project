/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/Perfect/Local.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

import Preliminaries.MoreOnAlgebra.Perfect.Local
public import Preliminaries.CohomologyOnSites.DerivedTensor.KFlatResolutionInstances
public import Preliminaries.CohomologyOnSites.DerivedTensor.ResolutionBySumsOfExtensionsByZero
public import Preliminaries.MoreOnAlgebra.Perfect.FibreCriterion.FibreCohomologyVanishing
public import Preliminaries.MoreOnAlgebra.Tor.DerivedExtensionScalars
import Preliminaries.MoreOnAlgebra.ExtendScalars.Flat
import Preliminaries.MoreOnAlgebra.Perfect.BaseChange
import Preliminaries.MoreOnAlgebra.Perfect.MinimalRepresentative
import Preliminaries.MoreOnAlgebra.PseudoCoherent.BaseChange
import Preliminaries.MoreOnAlgebra.Tor.DerivedExtensionScalarsTotalComp
import Preliminaries.Tags.StacksAttribute

/-!
# Perfectness and the derived fibres

Let `R` be a commutative ring and `K` a pseudo-coherent object of `D(R)`.  Whether `K` is perfect
can be read off the cohomology of the derived fibres `K ⊗ᴸ_R κ(p)`.

## Main results

* `DCAG.Perfect.fibreCohomologyVanishes_iff_isZero_homology`: the two forms of the condition that a
  cohomology module of a derived fibre is zero.
* `DCAG.Perfect.isPerfect_and_torAmplitude_iff_fibreCohomologyVanishes`: `K` is perfect of Tor
  amplitude in `[a, b]` if and only if the derived fibres have no cohomology outside `[a, b]`.
* `DCAG.Perfect.isPerfect_iff_isPerfect_at_primes_of_isBoundedBelow_and_stalkwise_criteria`:
  perfectness of the stalks.

## References

* [Stacks Project, Tag 068V](https://stacks.math.columbia.edu/tag/068V)
* [Stacks Project, Tag 068W](https://stacks.math.columbia.edu/tag/068W)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CochainComplex.DerivedExtensionScalars
open scoped TensorProduct

universe u v

attribute [local instance] HasDerivedCategory.standard

namespace DCAG.Perfect

variable {R : Type u} [CommRing R]

/-! ### The cohomology of a derived fibre -/

/-- Let `P` be a bounded above complex of projective modules that represents `K`. The base change of
`P` to `κ(p)` computes the cohomology of `K ⊗ᴸ_R κ(p)`. -/
private lemma isZero_homology_residueFieldComplex_iff (p : Ideal R) [p.IsPrime]
    (K : DerivedCategory (ModuleCat.{max u v} R)) (P : CochainComplex (ModuleCat.{max u v} R) ℤ)
    (b : ℤ) (hb : P.IsStrictlyLE b) (hP : ∀ j, Module.Projective R (P.X j))
    (e : DerivedCategory.Q.obj P ≅ K) (i : ℤ) :
    IsZero ((residueFieldComplex.{u, v} p P).homology i) ↔
      IsZero ((DerivedCategory.homologyFunctor (ModuleCat.{max u v} p.ResidueField) i).obj
        ((totalDerivedExtensionScalars.{u, u, v} (algebraMap R p.ResidueField)).functor.obj K)) :=
  let D := totalDerivedExtensionScalars.{u, u, v} (algebraMap R p.ResidueField)
  have (j : ℤ) : Projective (P.X j) :=
    have := hP j
    ModuleCat.projective_of_categoryTheory_projective _
  have : IsIso (D.comparison.app P) := D.comparison_isIso_of_projective P b
  Iso.isZero_iff (((DerivedCategory.homologyFunctorFactors _ i).app _).symm ≪≫
    (DerivedCategory.homologyFunctor _ i).mapIso
      ((asIso (D.comparison.app P)).symm ≪≫ D.functor.mapIso e))

/-- For a pseudo-coherent object `K`, the predicate `FibreCohomologyVanishes p K i` says that
`Hⁱ(K ⊗ᴸ_R κ(p))` is zero, for the canonical derived extension of scalars of [stacks 064H]. -/
theorem fibreCohomologyVanishes_iff_isZero_homology
    (p : Ideal R) [p.IsPrime] (K : DerivedCategory (ModuleCat.{max u v} R))
    (hK : DCAG.PseudoCoherence.IsPseudoCoherent K) (i : ℤ) :
    FibreCohomologyVanishes.{u, v} p K i ↔
      IsZero ((DerivedCategory.homologyFunctor (ModuleCat.{max u v} p.ResidueField) i).obj
        ((totalDerivedExtensionScalars.{u, u, v}
          (algebraMap R p.ResidueField)).functor.obj K)) := by
  have h (P) (hP : PseudoCoherence.IsBoundedAboveFiniteFree P) (e : DerivedCategory.Q.obj P ≅ K) :=
    isZero_homology_residueFieldComplex_iff p K P _ hP.upperBound.choose_spec
      (fun j ↦ have := (hP.finiteFree j).2; inferInstance) e i
  obtain ⟨P, hP, ⟨e⟩⟩ := hK
  exact ⟨fun ⟨Q, hQ, ⟨eQ⟩, hz⟩ ↦ (h Q hQ eQ).1 hz, fun hz ↦ ⟨P, hP, ⟨e⟩, (h P hP e).2 hz⟩⟩

/-- If `K` is represented by finite projective modules in the degrees `[a, b]`, then the derived
fibres have no cohomology outside `[a, b]`. -/
private lemma isZero_homology_fibre (p : Ideal R) [p.IsPrime]
    (K : DerivedCategory (ModuleCat.{max u v} R)) (P : CochainComplex (ModuleCat.{max u v} R) ℤ)
    (b : ℤ) (hb : P.IsStrictlyLE b) (hP : ∀ j, Module.Projective R (P.X j))
    (e : DerivedCategory.Q.obj P ≅ K) (i : ℤ) (hi : IsZero (P.X i)) :
    IsZero ((DerivedCategory.homologyFunctor (ModuleCat.{max u v} p.ResidueField) i).obj
      ((totalDerivedExtensionScalars.{u, u, v} (algebraMap R p.ResidueField)).functor.obj K)) :=
  (isZero_homology_residueFieldComplex_iff p K P b hb hP e i).1
    (ShortComplex.isZero_homology_of_isZero_X₂ _
      ((ModuleCat.extendScalars.{u, u, max v u} (algebraMap R p.ResidueField)).map_isZero hi))

/-! ### Tor amplitude -/

/-- If every maximal ideal misses an element with the property `P`, then finitely many such elements
generate the unit ideal. -/
private lemma exists_finset_span_eq_top (P : R → Prop)
    (h : ∀ m : Ideal R, m.IsMaximal → ∃ g, g ∉ m ∧ P g) :
    ∃ t : Finset R, (∀ g : t, P g) ∧ Ideal.span (Set.range ((↑) : t → R)) = ⊤ := by
  obtain ⟨t, ht, hspan⟩ := (Ideal.span_eq_top_iff_finite {g | P g}).1 <| by
    by_contra hne
    obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ hne
    obtain ⟨g, hg, hP⟩ := h m hm
    exact hg (hle (Ideal.subset_span hP))
  exact ⟨t, fun g ↦ ht g.2, by simpa using hspan⟩

section Pseudo

variable (K : DerivedCategory (ModuleCat.{max u v} R))
  (hK : DCAG.PseudoCoherence.IsPseudoCoherent K)
include hK

/-- If the derived fibre at `p` has no cohomology in degree `i`, neither has `K ⊗_R R_g` for some
`g ∉ p`. -/
private lemma exists_away_homology_isZero_of_fibre (p : Ideal R) [p.IsPrime] (i : ℤ)
    (hi : FibreCohomologyVanishes.{u, v} p K i) :
    ∃ g : R, g ∉ p ∧ IsZero ((DerivedCategory.homologyFunctor _ i).obj
      ((PseudoCoherence.localizationAwayFunctorAux.{u, v} g).obj K)) := by
  obtain ⟨g, hg, -, -, e, -⟩ := exists_localization_iso_biprod_truncGE_truncLE p K hK i hi
  let H := DerivedCategory.homologyFunctor (ModuleCat.{max u v} (Localization.Away g)) i
  have := preservesBinaryBiproducts_of_preservesBiproducts H
  refine ⟨g, hg, .of_iso ?_ (H.mapIso e ≪≫ H.mapBiprod _ _)⟩
  exact (biprod_isZero_iff _ _).2 ⟨DerivedCategory.isZero_of_isGE _ (i + 1) i (by lia),
    DerivedCategory.isZero_of_isLE _ (i - 1) i (by lia)⟩

/-- If the derived fibres at the maximal ideals have no cohomology in degree `i`, neither has `K`.
-/
private lemma homology_isZero_of_maximal_fibres (i : ℤ)
    (h : ∀ m : MaximalSpectrum R, FibreCohomologyVanishes.{u, v} m.asIdeal K i) :
    IsZero ((DerivedCategory.homologyFunctor (ModuleCat.{max u v} R) i).obj K) := by
  obtain ⟨t, ht, hspan⟩ := exists_finset_span_eq_top _ fun m hm ↦
    exists_away_homology_isZero_of_fibre K hK m i (h ⟨m, hm⟩)
  exact isZero_homology_of_localizationSpan _ hspan K i ht

/-- If `K` has no cohomology below `a`, and the derived fibre at `p` has none in degree `a - 1`,
then `K ⊗_R R_g` has a flat representative in degrees `≥ a` for some `g ∉ p`. -/
private lemma exists_away_hasFlatRepresentative (p : Ideal R) [p.IsPrime] (a : ℤ)
    (hlow : ∀ j : ℤ, j < a →
      IsZero ((DerivedCategory.homologyFunctor (ModuleCat.{max u v} R) j).obj K))
    (hfib : FibreCohomologyVanishes.{u, v} p K (a - 1)) :
    ∃ g : R, g ∉ p ∧ ∃ c : ℤ, HasFlatRepresentative
      ((PseudoCoherence.localizationAwayFunctorAux.{u, v} g).obj K) a c := by
  obtain ⟨g, hg, -, ⟨P, c, hPa, hPc, -, hP, ⟨e⟩, -⟩, -⟩ :=
    exists_localization_iso_biprod_truncGE_truncLE p K hK (a - 1) hfib
  have : IsIso ((DerivedCategory.TStructure.t.truncGEπ (a - 1 + 1)).app
      ((PseudoCoherence.localizationAwayFunctorAux.{u, v} g).obj K)) :=
    (DerivedCategory.TStructure.t.isGE_iff_isIso_truncGEπ_app _ _).1
      ((DerivedCategory.isGE_iff _ _).2 fun j hj ↦
        PseudoCoherence.localizationAway_homology_isZero g K j (hlow j (by lia)))
  exact ⟨g, hg, c, P, fun j ↦ have := hP j; inferInstance, by rwa [sub_add_cancel] at hPa, hPc,
    ⟨asIso ((DerivedCategory.TStructure.t.truncGEπ (a - 1 + 1)).app _) ≪≫ e⟩⟩

/-- If the derived fibres at the maximal ideals have no cohomology outside `[a, b]`, then `K` is
perfect and has a flat representative in `[a, b]`. -/
private lemma isPerfect_of_maximal_fibres (a b : ℤ)
    (h : ∀ m : MaximalSpectrum R, ∀ i : ℤ, i < a ∨ b < i →
      FibreCohomologyVanishes.{u, v} m.asIdeal K i) :
    IsPerfect K ∧ HasFlatRepresentative K a b := by
  have hvan (j : ℤ) (hj : j < a ∨ b < j) :=
    homology_isZero_of_maximal_fibres K hK j fun m ↦ h m j hj
  obtain ⟨t, ht, hspan⟩ := exists_finset_span_eq_top _ fun m hm ↦
    exists_away_hasFlatRepresentative K hK m a (fun j hj ↦ hvan j (.inl hj))
      (h ⟨m, hm⟩ (a - 1) (.inl (by lia)))
  exact isPerfect_and_hasFlatRepresentative_of_localizationSpan _ hspan K a b hK hvan ht

/-- **Stacks 068V.** Let `R` be a commutative ring, `a, b ∈ ℤ`, and let `K` be a pseudo-coherent
object of `D(R)`. The following are equivalent:
* `K` is perfect of Tor amplitude in `[a, b]`;
* `Hⁱ(K ⊗ᴸ_R κ(p)) = 0` for all primes `p` and `i ∉ [a, b]`;
* `Hⁱ(K ⊗ᴸ_R κ(m)) = 0` for all maximal ideals `m` and `i ∉ [a, b]`.

Tor amplitude in `[a, b]` is stated in both forms: `K` has a flat representative in these degrees,
and for every bounded above complex `E` of flat modules that represents `K` the complexes `E ⊗_R M`
have no cohomology in other degrees. -/
@[stacks 068V]
theorem isPerfect_and_torAmplitude_iff_fibreCohomologyVanishes (a b : ℤ) :
    let perfectWithTorAmplitude :=
      IsPerfect K ∧ HasFlatRepresentative K a b ∧
        ∀ E : CochainComplex (ModuleCat.{max u v} R) ℤ, TorAmplitude.BoundedAbove E →
          TorAmplitude.IsComplexOfFlats E → Nonempty (K ≅ DerivedCategory.Q.obj E) →
            TorAmplitude.HasTorAmplitudeIn E a b
    let primeVanishes := ∀ q : PrimeSpectrum R, ∀ i : ℤ, i < a ∨ b < i →
      FibreCohomologyVanishes.{u, v} q.asIdeal K i
    let maximalVanishes := ∀ m : MaximalSpectrum R, ∀ i : ℤ, i < a ∨ b < i →
      FibreCohomologyVanishes.{u, v} m.asIdeal K i
    (perfectWithTorAmplitude ↔ primeVanishes) ∧ (primeVanishes ↔ maximalVanishes) := by
  intro perfectWithTorAmplitude primeVanishes maximalVanishes
  have : Small.{max u v} R := small_max R
  have h₁ : HasFlatRepresentative K a b → primeVanishes := by
    intro hamp q i hi
    obtain ⟨E, hE, _, hb, ⟨e⟩⟩ :=
      (isPerfect_iff_pseudoCoherent_and_finiteTorDimension K).2 a b hK hamp
    exact (fibreCohomologyVanishes_iff_isZero_homology _ K hK i).2
      (isZero_homology_fibre _ K E b hb (fun j ↦ (hE j).2) e.symm i
        (hi.elim (E.isZero_of_isStrictlyGE a i ·) (E.isZero_of_isStrictlyLE b i ·)))
  have h₂ (h : maximalVanishes) : perfectWithTorAmplitude := by
    obtain ⟨hperf, hamp⟩ := isPerfect_of_maximal_fibres K hK a b h
    obtain ⟨A, hA, ha, hb, ⟨eA⟩⟩ := id hamp
    exact ⟨hperf, hamp, fun E hEb hE ⟨eE⟩ ↦
      TorAmplitude.termwise_torAmplitude_of_flat_representative E A a b hEb hE hA ha hb
        (eE.symm ≪≫ eA)⟩
  have h₃ (h : primeVanishes) : maximalVanishes := fun m ↦ h m.toPrimeSpectrum
  exact ⟨⟨fun h ↦ h₁ h.2.1, fun h ↦ h₂ (h₃ h)⟩, h₃, fun h ↦ h₁ (h₂ h).2.1⟩

end Pseudo

/-! ### Stalks -/

/-- If extension of scalars along `f` is exact, it is its own derived functor. -/
private noncomputable def derivedExtensionScalarsIso {A : Type u} [CommRing A] (f : R →+* A)
    [PreservesFiniteLimits (ModuleCat.extendScalars.{u, u, max v u} f)]
    [PreservesFiniteColimits (ModuleCat.extendScalars.{u, u, max v u} f)] :
    (totalDerivedExtensionScalars.{u, u, v} f).functor ≅
      (ModuleCat.extendScalars.{u, u, max v u} f).mapDerivedCategory :=
  let F := ModuleCat.extendScalars.{u, u, max v u} f
  let D := totalDerivedExtensionScalars.{u, u, v} f
  haveI := D.isLeftDerived
  let e : DerivedCategory.Q ⋙ F.mapDerivedCategory ≅
      extensionOfScalarsComplexGeneral.{u, v, u} f := F.mapDerivedCategoryFactors
  haveI := Functor.isLeftDerivedFunctor_of_inverts
    (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ)) F.mapDerivedCategory e
  Functor.leftDerivedUnique F.mapDerivedCategory D.functor D.comparison e.hom
    (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ))

/-- The stalk of an object at the prime ideal `p`. -/
private noncomputable abbrev stalk (K : DerivedCategory (ModuleCat.{max u v} R)) (p : Ideal R)
    [p.IsPrime] : DerivedCategory (ModuleCat.{max u v} (Localization.AtPrime p)) :=
  (totalDerivedExtensionScalars.{u, u, v} (algebraMap R (Localization.AtPrime p))).functor.obj K

/-- The derived fibre of an object at the prime ideal `p`. -/
private noncomputable abbrev fibre (K : DerivedCategory (ModuleCat.{max u v} R)) (p : Ideal R)
    [p.IsPrime] : DerivedCategory (ModuleCat.{max u v} p.ResidueField) :=
  (totalDerivedExtensionScalars.{u, u, v} (algebraMap R p.ResidueField)).functor.obj K

variable (K : DerivedCategory (ModuleCat.{max u v} R))

/-- If the stalk at `p` is perfect, the derived fibre has no cohomology in low degrees. -/
private theorem isZero_homology_fibre_of_isPerfect_stalk (p : Ideal R) [p.IsPrime]
    (h : IsPerfect (stalk.{u, v} K p)) :
    ∃ a : ℤ, ∀ i : ℤ, i < a →
      IsZero ((DerivedCategory.homologyFunctor _ i).obj (fibre.{u, v} K p)) := by
  obtain ⟨P, a, b, _, _, -, -, ⟨e⟩⟩ := isPerfect_derivedExtensionScalars.{u, u, v}
    (IsLocalRing.residue (Localization.AtPrime p)) _ h
  exact ⟨a, fun i hi ↦ (DerivedCategory.isZero_of_isGE (DerivedCategory.Q.obj P) a i hi).of_iso
    ((DerivedCategory.homologyFunctor _ i).mapIso
      (((totalDerivedExtensionScalarsComp.{u, v} (algebraMap R (Localization.AtPrime p))
        (IsLocalRing.residue (Localization.AtPrime p))).app K).symm ≪≫ e))⟩

/-- Let `f : R → A` be a ring map and `m` a prime of `A` over the prime `p` of `R`. If the derived
fibre of `K` at `p` has no cohomology in degree `i`, neither has that of `K ⊗ᴸ_R A` at `m`. -/
private lemma isZero_homology_fibre_of_comap {A : Type u} [CommRing A] (f : R →+* A)
    (p : Ideal R) [p.IsPrime] (m : Ideal A) [m.IsPrime] (hpm : p = m.comap f) (i : ℤ)
    (h : IsZero ((DerivedCategory.homologyFunctor _ i).obj (fibre.{u, v} K p))) :
    IsZero ((DerivedCategory.homologyFunctor _ i).obj
      (fibre.{u, v} ((totalDerivedExtensionScalars.{u, u, v} f).functor.obj K) m)) := by
  let l : p.ResidueField →+* m.ResidueField := Ideal.ResidueField.map p m f hpm
  have hl : l.Flat := by
    let _ := l.toAlgebra
    exact inferInstanceAs (Module.Flat p.ResidueField m.ResidueField)
  have hcomp : l.comp (algebraMap R p.ResidueField) = (algebraMap A m.ResidueField).comp f := by
    ext x
    simp [l, Ideal.ResidueField.map_algebraMap]
  have e := (totalDerivedExtensionScalarsComp.{u, v} (algebraMap R p.ResidueField) l).app K
  rw [hcomp] at e
  let F := ModuleCat.extendScalars.{u, u, max v u} l
  have : PreservesFiniteLimits F := ModuleCat.extendScalars_preservesFiniteLimits_of_flat _ hl
  have : PreservesFiniteColimits F := ModuleCat.extendScalars_preservesFiniteColimits _
  exact ((F.map_isZero h).of_iso
    ((PseudoCoherence.mapDerivedCategoryCompHomologyFunctorIso F i).app _)).of_iso
      ((DerivedCategory.homologyFunctor _ i).mapIso
        ((totalDerivedExtensionScalarsComp.{u, v} f (algebraMap A m.ResidueField)).app K ≪≫
          e.symm ≪≫ (derivedExtensionScalarsIso.{u, v} l).app _))

/-- If the stalks at the maximal ideals are perfect, so are the stalks at the prime ideals. -/
private theorem isPerfect_stalk_of_maximal
    (h : ∀ m : MaximalSpectrum R, IsPerfect (stalk.{u, v} K m.asIdeal)) (p : Ideal R) [p.IsPrime] :
    IsPerfect (stalk.{u, v} K p) := by
  obtain ⟨m, hm, hpm⟩ := Ideal.exists_le_maximal p Ideal.IsPrime.ne_top'
  have hle : m.primeCompl ≤ p.primeCompl.comap (RingHom.id R) := fun x hx hxp ↦ hx (hpm hxp)
  let g : Localization.AtPrime m →+* Localization.AtPrime p :=
    IsLocalization.map (Localization.AtPrime p) (RingHom.id R) hle
  have hg : g.comp (algebraMap R (Localization.AtPrime m)) =
      algebraMap R (Localization.AtPrime p) := by
    simp [g]
  have e := (totalDerivedExtensionScalarsComp.{u, v}
    (algebraMap R (Localization.AtPrime m)) g).app K
  rw [hg] at e
  exact isPerfect_of_iso e.symm (isPerfect_derivedExtensionScalars.{u, u, v} g _ (h ⟨m, hm⟩))

variable (hK : DCAG.PseudoCoherence.IsPseudoCoherent K)
include hK

/-- A pseudo-coherent object stays pseudo-coherent under derived extension of scalars. -/
private lemma isPseudoCoherent_derivedExtensionScalars {A : Type u} [CommRing A] (f : R →+* A) :
    PseudoCoherence.IsPseudoCoherent
      ((totalDerivedExtensionScalars.{u, u, v} f).functor.obj K) := by
  obtain ⟨P, hP, ⟨e⟩⟩ := hK
  obtain ⟨b, hb⟩ := hP.upperBound
  let _ : Algebra R A := f.toAlgebra
  let F := ModuleCat.extendScalars.{u, u, max u v} f
  let D := totalDerivedExtensionScalars.{u, u, v} f
  have (i : ℤ) : Module.Finite R (P.X i) := (hP.finiteFree i).1
  have (i : ℤ) : Module.Free R (P.X i) := (hP.finiteFree i).2
  have (i : ℤ) : Projective (P.X i) := ModuleCat.projective_of_categoryTheory_projective _
  have : P.IsStrictlyLE b := hb
  have : IsIso (D.comparison.app P) := D.comparison_isIso_of_projective P b
  exact ⟨(F.mapHomologicalComplex (ComplexShape.up ℤ)).obj P,
    ⟨⟨b, inferInstance⟩, fun i ↦ ⟨inferInstanceAs (Module.Finite A (A ⊗[R] P.X i)),
      inferInstanceAs (Module.Free A (A ⊗[R] P.X i))⟩⟩,
    ⟨(asIso (D.comparison.app P)).symm ≪≫ D.functor.mapIso e⟩⟩

/-- If the derived fibre at `p` has no cohomology in low degrees, the stalk at `p` is perfect. -/
private theorem isPerfect_stalk_of_isZero_homology_fibre (p : Ideal R) [p.IsPrime]
    (h : ∃ a : ℤ, ∀ i : ℤ, i < a →
      IsZero ((DerivedCategory.homologyFunctor _ i).obj (fibre.{u, v} K p))) :
    IsPerfect (stalk.{u, v} K p) := by
  obtain ⟨a, ha⟩ := h
  have hpc := isPseudoCoherent_derivedExtensionScalars.{u, v} K hK
    (algebraMap R (Localization.AtPrime p))
  obtain ⟨P, hP, ⟨e⟩⟩ := id hpc
  obtain ⟨b, hb⟩ := hP.upperBound
  refine (isPerfect_of_maximal_fibres.{u, v} _ hpc a b fun m i hi ↦
    (fibreCohomologyVanishes_iff_isZero_homology.{u, v} m.asIdeal _ hpc i).2 ?_).1
  have := m.isMaximal.isPrime
  refine hi.elim (fun hi ↦ isZero_homology_fibre_of_comap.{u, v} K _ p m.asIdeal ?_ i (ha i hi))
    fun hi ↦ isZero_homology_fibre.{u, v} _ _ P b hb
      (fun j ↦ have := (hP.finiteFree j).2; inferInstance) e i (P.isZero_of_isStrictlyLE b i hi)
  rw [IsLocalRing.eq_maximalIdeal m.isMaximal]
  exact Localization.AtPrime.under_maximalIdeal.symm

/-- A bounded below pseudo-coherent object with perfect stalks is perfect: by [stacks 0BYP] it is
perfect in a neighbourhood of every prime ideal. -/
private theorem isPerfect_of_isPerfect_stalk (hbounded : ∃ a : ℤ, K.IsGE a)
    (h : ∀ q : PrimeSpectrum R, IsPerfect (stalk.{u, v} K q.asIdeal)) : IsPerfect K := by
  obtain ⟨t, ht, hspan⟩ := exists_finset_span_eq_top (fun g : R ↦ IsPerfect
      ((PseudoCoherence.localizationAwayFunctorAux.{u, v} g).obj K)) fun m hm ↦ by
    obtain ⟨a, ha⟩ := isZero_homology_fibre_of_isPerfect_stalk K m (h ⟨m, hm.isPrime⟩)
    obtain ⟨g, hg, hperf, -⟩ :=
      exists_away_bounded_free_complex_representing_of_fibre_vanishing_below m K hK hbounded a ha
    have := (extendScalars_away_exact.{u, v} g).2.1
    have := (extendScalars_away_exact.{u, v} g).2.2
    exact ⟨g, hg, isPerfect_of_iso
      ((derivedExtensionScalarsIso.{u, v} (algebraMap R (Localization.Away g))).app K).symm hperf⟩
  exact isPerfect_of_localizationSpan _ hspan K ht

/-- **Stacks 068W.** Let `R` be a commutative ring and let `K` be a pseudo-coherent object of
`D(R)`. Consider:
* `K` is perfect;
* `K ⊗ᴸ_R R_p` is perfect for every prime ideal `p`;
* `K ⊗ᴸ_R R_m` is perfect for every maximal ideal `m`;
* for every prime ideal `p`, the cohomology of `K ⊗ᴸ_R κ(p)` is zero in low degrees;
* for every maximal ideal `m`, the cohomology of `K ⊗ᴸ_R κ(m)` is zero in low degrees.

The first implies the others, which are equivalent. If `K` is bounded below, all are equivalent. -/
@[stacks 068W]
theorem isPerfect_iff_isPerfect_at_primes_of_isBoundedBelow_and_stalkwise_criteria :
    let perfect := IsPerfect K
    let perfectAtPrimes := ∀ q : PrimeSpectrum R,
      IsPerfect ((CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{u, u, v}
        (algebraMap R (Localization.AtPrime q.asIdeal))).functor.obj K)
    let perfectAtMaximals := ∀ m : MaximalSpectrum R,
      IsPerfect ((CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{u, u, v}
        (algebraMap R (Localization.AtPrime m.asIdeal))).functor.obj K)
    let fibreVanishesBelowAtPrimes := ∀ q : PrimeSpectrum R,
      ∃ a : ℤ, ∀ i : ℤ, i < a →
        IsZero ((DerivedCategory.homologyFunctor
          (ModuleCat.{max u v} q.asIdeal.ResidueField) i).obj
            ((CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{u, u, v}
              (algebraMap R q.asIdeal.ResidueField)).functor.obj K))
    let fibreVanishesBelowAtMaximals := ∀ m : MaximalSpectrum R,
      ∃ a : ℤ, ∀ i : ℤ, i < a →
        IsZero ((DerivedCategory.homologyFunctor
          (ModuleCat.{max u v} m.asIdeal.ResidueField) i).obj
            ((CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{u, u, v}
              (algebraMap R m.asIdeal.ResidueField)).functor.obj K))
    (perfect → perfectAtPrimes) ∧
      (perfectAtPrimes ↔ perfectAtMaximals) ∧
      (perfectAtPrimes ↔ fibreVanishesBelowAtPrimes) ∧
      (perfectAtMaximals ↔ fibreVanishesBelowAtMaximals) ∧
      ((∃ a : ℤ, K.IsGE a) → (perfect ↔ perfectAtPrimes)) := by
  intro perfect perfectAtPrimes perfectAtMaximals fibreVanishesBelowAtPrimes
    fibreVanishesBelowAtMaximals
  have h₁ (h : perfect) : perfectAtPrimes := fun q ↦
    isPerfect_derivedExtensionScalars.{u, u, v} (algebraMap R (Localization.AtPrime q.asIdeal)) K h
  have h₂ (p : Ideal R) [p.IsPrime] : IsPerfect (stalk.{u, v} K p) ↔ ∃ a : ℤ, ∀ i : ℤ, i < a →
      IsZero ((DerivedCategory.homologyFunctor _ i).obj (fibre.{u, v} K p)) :=
    ⟨isZero_homology_fibre_of_isPerfect_stalk K p, isPerfect_stalk_of_isZero_homology_fibre K hK p⟩
  exact ⟨h₁, ⟨fun h m ↦ h m.toPrimeSpectrum, fun h q ↦ isPerfect_stalk_of_maximal K h q.asIdeal⟩,
    forall_congr' fun q ↦ h₂ q.asIdeal, forall_congr' fun m ↦ h₂ m.toPrimeSpectrum.asIdeal,
    fun hb ↦ ⟨h₁, isPerfect_of_isPerfect_stalk K hK hb⟩⟩

end DCAG.Perfect

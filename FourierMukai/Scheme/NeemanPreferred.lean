/-
Copyright (c) 2026 Formalization of Lank--Pauwels.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import FourierMukai.Scheme.AisleGenRingGeneration
import FourierMukai.Scheme.PreferredClass
import FourierMukai.WeakApproximability.CompactThick
import FourierMukai.WeakApproximability.GeneratorBridge
import Mathlib.Algebra.Homology.HomotopyCategory.HomComplexSingle
import Mathlib.Algebra.Homology.HomologicalComplexAbelian

/-!
# The ring object detects zero in `D(A-Mod)`

A nonzero map on cohomology of complexes over an abelian category gives a nonzero map in the
derived category (`exists_nonzero_derivedHom_of_nonzero_homology_map`), and the ring object
`A[0]` detects zero through its shifts in `D(A-Mod)` for every commutative ring
(`ringObject_isPaperGenerator`), without compactness or Noetherian hypotheses.  Neeman's
preferred class of `t`-structures is in `FourierMukai.Scheme.PreferredClass`.

## References

* [Nee24, Remark 2.11]
-/

@[expose] public section

namespace RelativeFM.NeemanPreferredM6

open RelativeWeakApprox
open CategoryTheory CategoryTheory.Limits
open CategoryTheory.Pretriangulated CategoryTheory.Triangulated

universe w v u

noncomputable section

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]

/-- A nonzero map from a projective object to a cohomology object gives a
nonzero morphism in the derived category from the corresponding single
complex. -/
lemma exists_nonzero_derivedHom_of_nonzero_homology_map
    {P : C} [Projective P] (K : CochainComplex C ℤ) (i : ℤ)
    (α : P ⟶ K.homology i) (hα : α ≠ 0) :
    ∃ f : DerivedCategory.Q.obj ((CochainComplex.singleFunctor C i).obj P) ⟶
      DerivedCategory.Q.obj (K⟦(0 : ℤ)⟧), f ≠ 0 := by
  let (n : ℤ) : Projective (((CochainComplex.singleFunctor C i).obj P).X n) := by
    change Projective (((HomologicalComplex.single C (ComplexShape.up ℤ) i).obj P).X n)
    infer_instance
  let : ((CochainComplex.singleFunctor C i).obj P).IsKProjective :=
    CochainComplex.isKProjective_of_projective _ i
  let z : P ⟶ K.cycles i := Projective.factorThru α (K.homologyπ i)
  let k : P ⟶ K.X i := z ≫ K.iCycles i
  have hk : k ≫ K.d i (i + 1) = 0 := by
    simp [k, Category.assoc]
  let c := CochainComplex.HomComplex.Cocycle.fromSingleMk k
    (show i + 0 = i by simp) (i + 1) rfl hk
  let x := CochainComplex.HomComplex.CohomologyClass.mk c
  refine ⟨DerivedCategory.homEquivOfIsKProjective _ _ x.toHom, ?_⟩
  intro hf
  have hto : x.toHom = 0 := by
    apply (DerivedCategory.homEquivOfIsKProjective
      ((CochainComplex.singleFunctor C i).obj P) (K⟦(0 : ℤ)⟧)).injective
    rw [hf]
    symm
    change DerivedCategory.homOfHomotopyHom _ _ 0 = 0
    simp only [DerivedCategory.homOfHomotopyHom, Functor.map_zero,
      Limits.zero_comp, Limits.comp_zero]
  have hx : x = 0 := by
    change CochainComplex.HomComplex.CohomologyClass.mk c = 0
    rw [CochainComplex.HomComplex.CohomologyClass.mk_eq_zero_iff]
    exact (CochainComplex.HomComplex.CohomologyClass.toHom_mk_eq_zero_iff c).mp hto
  have hc : c ∈ CochainComplex.HomComplex.coboundaries _ _ _ :=
    (CochainComplex.HomComplex.CohomologyClass.mk_eq_zero_iff c).mp hx
  dsimp only [c] at hc
  obtain ⟨g, hg⟩ :=
    (CochainComplex.HomComplex.Cocycle.fromSingleMk_mem_coboundaries_iff
      (f := k) (p := i) (q := i) (n := 0) (h := by simp) (q' := i + 1)
      (hq' := rfl) (hf := hk) (q'' := i - 1) (by omega)).mp hc
  have hlift : K.liftCycles k (i + 1) (by simp) hk = z := by
    rw [← cancel_mono (K.iCycles i), K.liftCycles_i]
  have hlift0 : K.liftCycles k (i + 1) (by simp) hk ≫ K.homologyπ i = 0 :=
    K.liftCycles_homologyπ_eq_zero_of_boundary k (i + 1) (by simp) g hg.symm
  have hz : z ≫ K.homologyπ i = 0 := by
    rwa [← hlift]
  exact hα ((Projective.factorThru_comp α (K.homologyπ i)).symm.trans hz)

/-- Unshifted-target form of `exists_nonzero_derivedHom_of_nonzero_homology_map`. -/
lemma exists_nonzero_derivedHom_of_nonzero_homology_map'
    {P : C} [Projective P] (K : CochainComplex C ℤ) (i : ℤ)
    (α : P ⟶ K.homology i) (hα : α ≠ 0) :
    ∃ f : DerivedCategory.Q.obj ((CochainComplex.singleFunctor C i).obj P) ⟶
      DerivedCategory.Q.obj K, f ≠ 0 := by
  obtain ⟨f, hf⟩ := exists_nonzero_derivedHom_of_nonzero_homology_map K i α hα
  let e : DerivedCategory.Q.obj (K⟦(0 : ℤ)⟧) ≅ DerivedCategory.Q.obj K :=
    DerivedCategory.Q.mapIso ((shiftFunctorZero (CochainComplex C ℤ) ℤ).app K)
  refine ⟨f ≫ e.hom, ?_⟩
  intro h
  apply hf
  rw [← cancel_mono e.hom]
  simpa only [Limits.zero_comp] using h

end

section RingGenerator

variable (A : Type u) [CommRing A]

attribute [local instance] HasDerivedCategory.standard

/-- The regular module generates `D(A-Mod)` in Neeman's ordinary sense:
an object is zero as soon as every map into it from every shift of `A[0]`
vanishes. -/
theorem ringObject_isPaperGenerator : IsPaperGenerator (ringObject A) := by
  intro E hE
  let K := DerivedCategory.Q.objPreimage E
  let eK : DerivedCategory.Q.obj K ≅ E := DerivedCategory.Q.objObjPreimageIso E
  have hH : ∀ i : ℤ, IsZero ((DerivedCategory.homologyFunctor (ModuleCat.{u} A) i).obj E) := by
    intro i
    rw [ModuleCat.isZero_iff_subsingleton]
    let H := (DerivedCategory.homologyFunctor (ModuleCat.{u} A) i).obj E
    have hz : ∀ z : H, z = 0 := by
      intro z
      by_contra hnz
      let α : ModuleCat.of A A ⟶ H :=
        ModuleCat.ofHom (LinearMap.toSpanSingleton A H z)
      have hα : α ≠ 0 := by
        intro h
        have h1 := congrArg (fun φ : ModuleCat.of A A ⟶ H => φ.hom 1) h
        apply hnz
        simpa [α] using h1
      let eH : K.homology i ≅ H :=
        (DerivedCategory.homologyFunctorFactors (ModuleCat.{u} A) i).symm.app K ≪≫
          (DerivedCategory.homologyFunctor (ModuleCat.{u} A) i).mapIso eK
      obtain ⟨f, hf⟩ := exists_nonzero_derivedHom_of_nonzero_homology_map'
        K i (α ≫ eH.inv) (by
          intro hzero
          apply hα
          rw [← cancel_mono eH.inv]
          simpa using hzero)
      let s : ringObject A⟦-i⟧ ≅
          DerivedCategory.Q.obj ((CochainComplex.singleFunctor (ModuleCat.{u} A) i).obj
            (ModuleCat.of A A)) :=
        ((DerivedCategory.singleFunctors (ModuleCat.{u} A)).shiftIso
          (-i) i 0 (by omega)).app (ModuleCat.of A A) ≪≫
          (DerivedCategory.singleFunctorIsoCompQ (ModuleCat.{u} A) i).app (ModuleCat.of A A)
      have hzero := hE (-i) (s.hom ≫ f ≫ eK.hom)
      have hzero' : s.hom ≫ f = 0 := by
        rw [← cancel_mono eK.hom]
        simpa only [Category.assoc, Limits.zero_comp] using hzero
      apply hf
      rw [← cancel_epi s.hom]
      simpa only [Limits.comp_zero] using hzero'
    exact ⟨fun x y => (hz x).trans (hz y).symm⟩
  let : E.IsLE 0 := (DerivedCategory.isLE_iff E 0).2 (fun i _ => hH i)
  let : E.IsGE 1 := (DerivedCategory.isGE_iff E 1).2 (fun i _ => hH i)
  exact DerivedCategory.TStructure.t.isZero E 0 1 (by omega)

end RingGenerator

end RelativeFM.NeemanPreferredM6

#print axioms RelativeFM.NeemanPreferredM6.exists_nonzero_derivedHom_of_nonzero_homology_map
#print axioms RelativeFM.NeemanPreferredM6.exists_nonzero_derivedHom_of_nonzero_homology_map'
#print axioms RelativeFM.NeemanPreferredM6.ringObject_isPaperGenerator

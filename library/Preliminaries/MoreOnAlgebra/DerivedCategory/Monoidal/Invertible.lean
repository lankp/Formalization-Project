/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/DerivedCategory/Monoidal/Invertible.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import Mathlib
public import Mathlib.Algebra.Category.ModuleCat.Ext.HasExt
public import Mathlib.Algebra.Category.ModuleCat.Simple
public import Mathlib.Algebra.Module.LocalizedModule.Away
public import Mathlib.CategoryTheory.Preadditive.Schur
public import Mathlib.RingTheory.Localization.Away.Lemmas
public import Mathlib.RingTheory.SimpleModule.Rank
public import Preliminaries.Categories.Monoidal.InvertibleObject
public import Preliminaries.CommutativeAlgebra.Homology.FiniteFreeComplex.ReductionModNonzerodivisor
public import Preliminaries.CommutativeAlgebra.Homology.FiniteFreeComplex.TrivialIsoOfExact
public import Preliminaries.CommutativeAlgebra.Module.LocallyFree.FiniteProjective
public import Preliminaries.DerivedCategories.CompactGenerationAdjunction
public import Preliminaries.MoreOnAlgebra.DerivedCategory.CompactObjects
public import Preliminaries.MoreOnAlgebra.DerivedCategory.MapHomologyIso
public import Preliminaries.MoreOnAlgebra.HomComplex.DerivedAdjunction
public import Preliminaries.MoreOnAlgebra.LeftDual
public import Preliminaries.MoreOnAlgebra.LiftAcyclicComplex
public import Preliminaries.MoreOnAlgebra.Perfect.BaseChange
public import Preliminaries.MoreOnAlgebra.Perfect.LargeUniverse
public import Preliminaries.MoreOnAlgebra.Perfect.Local
public import Preliminaries.MoreOnAlgebra.Perfect.MinimalRepresentative
public import Preliminaries.MoreOnAlgebra.Projective.Invertible
public import Preliminaries.MoreOnAlgebra.Projective.Nakayama
public import Preliminaries.MoreOnAlgebra.Projective.StablyFreeLift
public import Preliminaries.MoreOnAlgebra.PseudoCoherent.Local
public import Preliminaries.MoreOnAlgebra.PseudoCoherent.Relative.Defs
public import Preliminaries.MoreOnAlgebra.Tor.BaseChangeTensorIso
public import Preliminaries.MoreOnAlgebra.Tor.DerivedExtensionScalarsHomology

/-!
# Invertible objects in the derived category

## Main definitions

* `DerivedCategory.Invertible.IsLocallyShiftedUnit`: on a principal neighbourhood of each prime the
  object is a shift of the ring
* `DerivedCategory.Invertible.SplitsAsCohomology`: the object is the direct sum of its cohomology
  modules, of which finitely many are nonzero
* `DerivedCategory.Invertible.HasInvertibleCohomologyDecomposition`: the cohomology modules are
  invertible over the factors of a finite product decomposition of the ring

## Main results

* `DerivedCategory.Invertible.isInvertible_iff_locallyShiftedUnit`: an object is invertible if and
  only if it is locally a shift of the ring; it is then perfect, the sum of its cohomology modules,
  and these are finite projective and invertible over the factors of a product decomposition
* `DerivedCategory.Invertible.isLocallyShiftedUnit_of_isPerfect_of_maximalFibre_finrank`: a perfect
  object whose fibre at each maximal ideal has one cohomology module, of rank one, is locally a
  shift of the ring

## Implementation notes

The monoidal structure on `D(R)` is given by the derived tensor product.  In `SplitsAsCohomology`
the sum is over a finite interval of degrees outside which the cohomology vanishes.

## References

* [Stacks Project, Tag 0FNT](https://stacks.math.columbia.edu/tag/0FNT)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CochainComplex.DerivedExtensionScalars

universe u

namespace DerivedCategory.Invertible

attribute [local instance] HasDerivedCategory.standard

variable {R : Type u} [CommRing R]

/-- An object `M` of `D(R)` is locally a shift of the ring if each prime has a principal
neighbourhood `D(f)` such that the derived localization `M_f` is a shift of `R_f`. -/
def IsLocallyShiftedUnit (M : DerivedCategory (ModuleCat.{u} R)) : Prop :=
  ∀ (p : Ideal R), p.IsPrime →
    ∃ f : R, f ∉ p ∧ ∃ n : ℤ,
      let Rf := Localization.Away f
      let Mf :=
        (totalDerivedExtensionScalars.{u, u, u} (algebraMap R Rf)).functor.obj M
      Nonempty (Mf ≅
        (DerivedCategory.singleFunctor (ModuleCat.{u} Rf) n).obj
          (ModuleCat.of Rf Rf))

/-- An object of `D(R)` is the direct sum of its cohomology modules in a finite interval of degrees,
and has no other cohomology. -/
def SplitsAsCohomology (M : DerivedCategory (ModuleCat.{u} R)) : Prop :=
  ∃ a b : ℤ,
    (∀ n : ℤ, n ∉ Set.Icc a b →
      IsZero ((DerivedCategory.homologyFunctor (ModuleCat.{u} R) n).obj M)) ∧
    Nonempty (M ≅ ∐ fun n : Set.Icc a b ↦
      (DerivedCategory.singleFunctor (ModuleCat.{u} R) n.1).obj
        ((DerivedCategory.homologyFunctor (ModuleCat.{u} R) n.1).obj M))

/-- An object `M` of `D(R)` has its cohomology in an interval `[a, b]`, and `R` is a product of
rings `R_n` for `a ≤ n ≤ b` such that `Hⁿ(M)` is an invertible module over `R_n`. -/
def HasInvertibleCohomologyDecomposition (M : DerivedCategory (ModuleCat.{u} R)) : Prop :=
  ∃ a b : ℤ,
    let I := Set.Icc a b
    ∃ (Rn : I → Type u) (_ : ∀ n, CommRing (Rn n))
      (e : R ≃+* ∀ n, Rn n)
      (L : ∀ n, ModuleCat.{u} (Rn n)),
      (∀ n, Module.Invertible (Rn n) (L n)) ∧
        (∀ n, Nonempty
          (((DerivedCategory.homologyFunctor (ModuleCat.{u} R) n.1).obj M) ≅
            (ModuleCat.restrictScalars
              ((Pi.evalRingHom Rn n).comp e.toRingHom)).obj (L n))) ∧
        ∀ n : ℤ, n ∉ I →
          IsZero ((DerivedCategory.homologyFunctor (ModuleCat.{u} R) n).obj M)

open CategoryTheory.MonoidalCategory

universe v w

open scoped DirectSum TensorProduct

/-- A finite projective module, placed in one degree, is perfect. -/
private theorem isPerfect_singleFunctor_obj (N : ModuleCat.{v} R) [Module.Finite R N]
    [Module.Projective R N] (n : ℤ) :
    DCAG.Perfect.IsPerfect ((DerivedCategory.singleFunctor (ModuleCat.{v} R) n).obj N) := by
  let P := (CochainComplex.singleFunctor (ModuleCat.{v} R) n).obj N
  have h (i : ℤ) : Module.Finite R (P.X i) ∧ Module.Projective R (P.X i) := by
    by_cases hi : i = n
    · subst i
      let e := (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) n N).toLinearEquiv
      exact ⟨Module.Finite.equiv e.symm, Module.Projective.of_equiv' e.symm⟩
    · have hz := HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) n N i hi
      have : Subsingleton (P.X i) := ModuleCat.isZero_iff_subsingleton.mp hz
      exact ⟨inferInstance, Module.Projective.of_free⟩
  exact ⟨P, n, n, inferInstance, inferInstance, fun i ↦ (h i).1,
    fun i ↦ (h i).2, ⟨(DerivedCategory.singleFunctorIsoCompQ (ModuleCat.{v} R) n).app N⟩⟩

/-- An invertible object of `D(R)` is perfect. -/
private theorem isPerfect_of_isInvertible (M : DerivedCategory (ModuleCat.{u} R)) :
    let m := (derivedCategory_symmetricMonoidalCategory R).choose
    letI := m
    MonoidalCategory.IsInvertible M → DCAG.Perfect.IsPerfect M := by
  intro m
  let := m
  intro ⟨h⟩
  let D := DerivedCategory (ModuleCat.{u} R)
  let U := (DerivedCategory.singleFunctor (ModuleCat.{u} R) 0).obj (ModuleCat.of R R)
  let j := CochainComplex.DerivedTensor.monoidalUnitIsoSingleFunctorObj R
  have : IsCompactObject.{u} U :=
    (DCAG.Perfect.isPerfect_iff_isCompactObject U).mp
      (isPerfect_singleFunctor_obj (ModuleCat.of R R) 0)
  have : IsCompactObject.{u} (𝟙_ D) :=
    isCompactObject_of_iso j inferInstance
  let E := h.tensorLeftEquivalence
  have : E.functor.Additive := Functor.additive_of_preserves_binary_products _
  have : E.inverse.Additive := Functor.additive_of_preserves_binary_products _
  have : IsCompactObject.{u} (M ⊗ (𝟙_ D)) :=
    isCompactObject_map_of_adjunction E.toAdjunction inferInstance
  have : IsCompactObject.{u} M :=
    isCompactObject_of_iso (MonoidalCategory.rightUnitor M).symm inferInstance
  exact (DCAG.Perfect.isPerfect_iff_isCompactObject M).mpr this

/-- If each prime has a principal neighbourhood with a property `P`, then finitely many of them
cover the spectrum. -/
private theorem exists_finite_principal_cover {P : R → Prop}
    (hP : ∀ p : Ideal R, p.IsPrime → ∃ f, f ∉ p ∧ P f) :
    ∃ s : Finset R, Ideal.span (s : Set R) = ⊤ ∧ ∀ f ∈ s, P f := by
  classical
  have hspan : Ideal.span {f : R | P f} = ⊤ := by
    by_contra h
    obtain ⟨p, hp, hle⟩ := Ideal.exists_le_maximal _ h
    obtain ⟨f, hf, hPf⟩ := hP p hp.isPrime
    exact hf (hle (Ideal.subset_span hPf))
  obtain ⟨s, hs, htop⟩ := (Ideal.span_eq_top_iff_finite _).mp hspan
  exact ⟨s, htop, fun f hf ↦ hs hf⟩

/-- The derived base change to `R_f` is the localization on the derived categories. -/
private def localizationAwayIso (f : R) :
    (totalDerivedExtensionScalars.{u, u, v} (algebraMap R (Localization.Away f))).functor ≅
      DCAG.PseudoCoherence.localizationAwayFunctorAux.{u, v} f := by
  let F := CochainComplex.DerivedTensor.extensionScalars.{u, u, v}
    (algebraMap R (Localization.Away f))
  let D := totalDerivedExtensionScalars.{u, u, v} (algebraMap R (Localization.Away f))
  have : F.PreservesHomology := CochainComplex.DerivedTensor.extensionScalars_preservesHomology _
    (RingHom.flat_algebraMap_iff.mpr
      (IsLocalization.flat (Localization.Away f) (Submonoid.powers f)))
  have : PreservesFiniteLimits F := F.preservesFiniteLimits_of_preservesHomology
  have : IsIso D.comparison := Functor.isIso_of_isLeftDerivedFunctor_of_inverts
    D.functor D.comparison (W := HomologicalComplex.quasiIso
      (ModuleCat.{max u v} R) (ComplexShape.up ℤ)) (by
        intro X Y g hg
        have : QuasiIso g := hg
        change IsIso (DerivedCategory.Q.map ((F.mapHomologicalComplex _).map g))
        infer_instance)
  change D.functor ≅ F.mapDerivedCategory
  exact Localization.liftNatIso DerivedCategory.Q (HomologicalComplex.quasiIso _ _)
    (DerivedCategory.Q ⋙ D.functor) (DerivedCategory.Q ⋙ F.mapDerivedCategory) _ _
    (asIso D.comparison ≪≫ F.mapDerivedCategoryFactors.symm)

/-- An object which is locally a shift of the ring is perfect. -/
private theorem isPerfect_of_isLocallyShiftedUnit (M : DerivedCategory (ModuleCat.{u} R))
    (hM : IsLocallyShiftedUnit M) :
    DCAG.Perfect.IsPerfect M := by
  obtain ⟨s, hs, hlocal⟩ := exists_finite_principal_cover hM
  apply DCAG.Perfect.isPerfect_of_localizationSpan (fun f : s ↦ (f : R))
    (by convert hs using 1; congr 1; ext x; simp) M
  intro f
  obtain ⟨n, ⟨e⟩⟩ := hlocal f f.property
  exact DCAG.Perfect.isPerfect_of_iso (((localizationAwayIso.{u, u} (f : R)).app M).symm ≪≫ e)
    (isPerfect_singleFunctor_obj (ModuleCat.of (Localization.Away (f : R))
      (Localization.Away (f : R))) n)

/-- `Hⁿ(M_f)` is the localization of `Hⁿ(M)`. -/
private def localizedHomologyLinearEquiv (M : DerivedCategory (ModuleCat.{u} R)) (f : R) (n : ℤ) :
    ((DerivedCategory.homologyFunctor (ModuleCat.{u} (Localization.Away f)) n).obj
      ((totalDerivedExtensionScalars.{u, u, u}
        (algebraMap R (Localization.Away f))).functor.obj M)) ≃ₗ[Localization.Away f]
      LocalizedModule.Away f
        ((DerivedCategory.homologyFunctor (ModuleCat.{u} R) n).obj M) := by
  let N := (DerivedCategory.homologyFunctor (ModuleCat.{u} (Localization.Away f)) n).obj
    ((totalDerivedExtensionScalars.{u, u, u}
      (algebraMap R (Localization.Away f))).functor.obj M)
  let N' := (ModuleCat.restrictScalars (algebraMap R (Localization.Away f))).obj N
  letI : Module (Localization.Away f) N' := inferInstanceAs (Module (Localization.Away f) N)
  let e : N' ≃ₗ[R] LocalizedModule.Away f
      ((DerivedCategory.homologyFunctor (ModuleCat.{u} R) n).obj M) :=
    ((CochainComplex.DerivedTensor.derivedExtensionScalarsAwayHomologyIso.{u, u} f n).app
      M).toLinearEquiv
  have : IsScalarTower R (Localization.Away f) N' :=
    IsScalarTower.of_algebraMap_smul (fun _ _ ↦ rfl)
  exact e.extendScalarsOfIsLocalization (Submonoid.powers f) (Localization.Away f)

/-- The homology of a single-degree object vanishes away from that degree. -/
private theorem isZero_homology_singleFunctor_obj_of_ne {S : Type u} [CommRing S]
    (N : ModuleCat.{u} S) {n i : ℤ} (hi : i ≠ n) :
    IsZero ((DerivedCategory.homologyFunctor (ModuleCat.{u} S) i).obj
      ((DerivedCategory.singleFunctor (ModuleCat.{u} S) n).obj N)) := by
  rcases lt_or_gt_of_ne hi with hi | hi
  · exact DerivedCategory.isZero_of_isGE _ n i hi
  · exact DerivedCategory.isZero_of_isLE _ n i hi

/-- A finite free module placed in one degree has finite free cohomology. -/
private theorem finite_free_homology_singleFunctor_obj (N : ModuleCat.{u} R) [Module.Finite R N]
    [Module.Free R N] (n i : ℤ) :
    let H := (DerivedCategory.homologyFunctor (ModuleCat.{u} R) i).obj
      ((DerivedCategory.singleFunctor (ModuleCat.{u} R) n).obj N)
    Module.Finite R H ∧ Module.Free R H := by
  dsimp only
  by_cases hi : i = n
  · subst i
    let e : ((DerivedCategory.homologyFunctor (ModuleCat.{u} R) n).obj
        ((DerivedCategory.singleFunctor (ModuleCat.{u} R) n).obj N)) ≃ₗ[R] N :=
      ((DerivedCategory.singleFunctorCompHomologyFunctorIso
      (ModuleCat.{u} R) n).app N).toLinearEquiv
    exact ⟨Module.Finite.equiv e.symm, Module.Free.of_equiv e.symm⟩
  · have := ModuleCat.isZero_iff_subsingleton.mp
      (isZero_homology_singleFunctor_obj_of_ne N hi)
    exact ⟨inferInstance, inferInstance⟩

/-- An object which is locally a shift of the ring has finite projective cohomology. -/
private theorem finite_projective_homology_of_isLocallyShiftedUnit
    (M : DerivedCategory (ModuleCat.{u} R)) (hM : IsLocallyShiftedUnit M) (i : ℤ) :
    Module.Finite R ((DerivedCategory.homologyFunctor (ModuleCat.{u} R) i).obj M) ∧
      Module.Projective R ((DerivedCategory.homologyFunctor (ModuleCat.{u} R) i).obj M) := by
  obtain ⟨s, hs, hlocal⟩ := exists_finite_principal_cover hM
  apply ((Module.finite_projective_tfae R
    ((DerivedCategory.homologyFunctor (ModuleCat.{u} R) i).obj M)).out 7 2).mp
  refine ⟨s, hs, ?_⟩
  intro f hf
  obtain ⟨n, ⟨e⟩⟩ := hlocal f hf
  let H := DerivedCategory.homologyFunctor (ModuleCat.{u} (Localization.Away f)) i
  let j := ((H.mapIso e).toLinearEquiv).symm.trans (localizedHomologyLinearEquiv M f i)
  obtain ⟨hfin, hfree⟩ := finite_free_homology_singleFunctor_obj
    (ModuleCat.of (Localization.Away f) (Localization.Away f)) n i
  have := hfin
  have := hfree
  exact ⟨Module.Free.of_equiv j, Module.Finite.equiv j⟩

/-- A bounded derived object with projective cohomology is the coproduct of its shifted
cohomology modules. -/
private theorem nonempty_iso_coproduct_singleFunctor_obj_homology
    (M : DerivedCategory (ModuleCat.{u} R)) (a b : ℤ) [M.IsGE a] [M.IsLE b]
    (hproj : ∀ n : ℤ, Module.Projective R
      ((DerivedCategory.homologyFunctor (ModuleCat.{u} R) n).obj M)) :
    Nonempty (M ≅ ∐ fun n : Set.Icc a b ↦
      (DerivedCategory.singleFunctor (ModuleCat.{u} R) n.1).obj
        ((DerivedCategory.homologyFunctor (ModuleCat.{u} R) n.1).obj M)) := by
  obtain ⟨j⟩ :=
    DerivedCategory.nonempty_iso_biproduct_singleFunctor_obj_homology_of_forall_ext_eq_zero
      M a b (fun i _ p _ hp x ↦ by
        have := hproj i
        have : Projective ((DerivedCategory.homologyFunctor (ModuleCat.{u} R) i).obj M) :=
          inferInstance
        exact x.eq_zero_of_hasProjectiveDimensionLT 1 (by lia))
  let q : (Finset.Icc a b : Finset ℤ) ≃ Set.Icc a b :=
    { toFun := fun i ↦ ⟨i, Finset.mem_Icc.mp i.property⟩
      invFun := fun i ↦ ⟨i, Finset.mem_Icc.mpr i.property⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let G := fun n : Set.Icc a b ↦
    (DerivedCategory.singleFunctor (ModuleCat.{u} R) n.1).obj
      ((DerivedCategory.homologyFunctor (ModuleCat.{u} R) n.1).obj M)
  exact ⟨j ≪≫ biproduct.whiskerEquiv (g := G) q (fun _ ↦ Iso.refl _) ≪≫
    biproduct.isoCoproduct G⟩

/-- A perfect object with projective cohomology is the direct sum of its cohomology modules. -/
private theorem splitsAsCohomology_of_isPerfect_of_projective_homology
    (M : DerivedCategory (ModuleCat.{u} R)) (hM : DCAG.Perfect.IsPerfect M)
    (hproj : ∀ n : ℤ, Module.Projective R
      ((DerivedCategory.homologyFunctor (ModuleCat.{u} R) n).obj M)) :
    SplitsAsCohomology M := by
  obtain ⟨P, a, b, ha, hb, _, _, ⟨e⟩⟩ := hM
  have := ha
  have := hb
  have : M.IsGE a := DerivedCategory.TStructure.t.isGE_of_iso e.symm a
  have : M.IsLE b := DerivedCategory.TStructure.t.isLE_of_iso e.symm b
  have hvan (n : ℤ) (hn : n ∉ Set.Icc a b) :
      IsZero ((DerivedCategory.homologyFunctor (ModuleCat.{u} R) n).obj M) := by
    simp only [Set.mem_Icc, not_and_or, not_le] at hn
    rcases hn with hn | hn
    · exact M.isZero_of_isGE a n hn
    · exact M.isZero_of_isLE b n hn
  exact ⟨a, b, hvan, nonempty_iso_coproduct_singleFunctor_obj_homology M a b hproj⟩

/-- An object which is locally a shift of the ring is the direct sum of its cohomology modules. -/
private theorem splitsAsCohomology_of_isLocallyShiftedUnit (M : DerivedCategory (ModuleCat.{u} R))
    (hM : IsLocallyShiftedUnit M) :
    SplitsAsCohomology M :=
  splitsAsCohomology_of_isPerfect_of_projective_homology M
    (isPerfect_of_isLocallyShiftedUnit M hM)
    (fun n ↦ (finite_projective_homology_of_isLocallyShiftedUnit M hM n).2)

/-- If a complex `P` is isomorphic to `N` placed in degree `n`, then `N` is isomorphic to the term
of `P` in degree `n`. -/
private def singleObjIsoOfXIso {S : Type u} [CommRing S] {P : CochainComplex (ModuleCat.{u} S) ℤ}
    {n : ℤ} {N B : ModuleCat.{u} S} (q : P ≅ (CochainComplex.singleFunctor _ n).obj N)
    (j : P.X n ≅ B) : N ≅ B :=
  (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) n N).symm ≪≫
    (HomologicalComplex.eval _ _ n).mapIso q.symm ≪≫ j

/-- A perfect object whose derived fibre at each maximal ideal has a single cohomology module, of
rank one, is locally a shift of the ring. -/
theorem isLocallyShiftedUnit_of_isPerfect_of_maximalFibre_finrank
    (M : DerivedCategory (ModuleCat.{u} R)) (hM : DCAG.Perfect.IsPerfect M)
    (hrank : ∀ (m : Ideal R) (_ : m.IsMaximal), ∃ n : ℤ, ∀ i : ℤ,
      Module.finrank m.ResidueField
        ((DerivedCategory.homologyFunctor (ModuleCat.{u} m.ResidueField) i).obj
          ((totalDerivedExtensionScalars.{u, u, u}
            (algebraMap R m.ResidueField)).functor.obj M)) = if i = n then 1 else 0) :
    IsLocallyShiftedUnit M := by
  intro p hp
  have := hp
  obtain ⟨m, hmMax, hpm⟩ := Ideal.exists_le_maximal p hp.ne_top
  have : m.IsMaximal := hmMax
  have : m.IsPrime := hmMax.isPrime
  obtain ⟨n, hn⟩ := hrank m hmMax
  obtain ⟨_, _, f, hf, P, a, b, _, _, hterms, ⟨e⟩⟩ :=
    DCAG.Perfect.exists_away_bounded_free_complex_representing m M hM
  have hzero (i : ℤ) (hi : i ≠ n) : IsZero (P.X i) := by
    obtain ⟨j⟩ := hterms i
    rw [hn i, ite_eq_right hi] at j
    exact (ModuleCat.isZero_of_subsingleton _).of_iso j
  have : P.IsStrictlyGE n := (CochainComplex.isStrictlyGE_iff P n).mpr
    (fun i hi ↦ hzero i (by lia))
  have : P.IsStrictlyLE n := (CochainComplex.isStrictlyLE_iff P n).mpr
    (fun i hi ↦ hzero i (by lia))
  obtain ⟨j⟩ := hterms n
  rw [hn n, ite_eq_left rfl] at j
  let jn : P.X n ≅ ModuleCat.of (Localization.Away f) (Localization.Away f) :=
    j ≪≫ (ULift.moduleEquiv.trans
      (LinearEquiv.funUnique (Fin 1) (Localization.Away f) (Localization.Away f))).toModuleIso
  obtain ⟨N, ⟨q⟩⟩ := P.exists_iso_single n
  let qn := singleObjIsoOfXIso q jn
  exact ⟨f, fun hfp ↦ hf (hpm hfp), n, ⟨e.symm ≪≫ DerivedCategory.Q.mapIso q ≪≫
    ((DerivedCategory.singleFunctorIsoCompQ _ n).app N).symm ≪≫
    (DerivedCategory.singleFunctor _ n).mapIso qn⟩⟩

/-- The derived base change of the ring is the ring. -/
private def derivedExtensionScalarsUnitIso {A : Type u} [CommRing A] (f : R →+* A) :
    (totalDerivedExtensionScalars.{u, u, u} f).functor.obj
      ((DerivedCategory.singleFunctor (ModuleCat.{u} R) 0).obj (ModuleCat.of R R)) ≅
      (DerivedCategory.singleFunctor (ModuleCat.{u} A) 0).obj (ModuleCat.of A A) := by
  letI := f.toAlgebra
  let D := totalDerivedExtensionScalars.{u, u, u} f
  let F := CochainComplex.DerivedTensor.extensionScalars.{u, u, u} f
  let P : CochainComplex (ModuleCat.{u} R) ℤ := 𝟙_ _
  have hP : P.KFlat := by
    intro K hK
    exact HomologicalComplex.Acyclic.of_iso (rightUnitor K).symm hK
  have : IsIso (D.comparison.app P) := D.comparison_isIso_of_kFlat P hP
  exact D.functor.mapIso ((DerivedCategory.singleFunctorIsoCompQ _ 0).app (ModuleCat.of R R)) ≪≫
    asIso (D.comparison.app P) ≪≫
    DerivedCategory.Q.mapIso
      ((HomologicalComplex.singleMapHomologicalComplex F (ComplexShape.up ℤ) 0).app
        (ModuleCat.of R R)) ≪≫
    ((DerivedCategory.singleFunctorIsoCompQ _ 0).app (F.obj (ModuleCat.of R R))).symm ≪≫
    (DerivedCategory.singleFunctor _ 0).mapIso
      (TensorProduct.AlgebraTensorModule.rid R A A).toModuleIso

/-- The derived base change of an invertible object is invertible. -/
private theorem isInvertible_derivedExtensionScalars {A : Type u} [CommRing A] (f : R →+* A)
    (M : DerivedCategory (ModuleCat.{u} R)) :
    letI := (derivedCategory_symmetricMonoidalCategory R).choose
    letI := (derivedCategory_symmetricMonoidalCategory A).choose
    IsInvertible M → IsInvertible ((totalDerivedExtensionScalars.{u, u, u} f).functor.obj M) := by
  let := (derivedCategory_symmetricMonoidalCategory R).choose
  let := (derivedCategory_symmetricMonoidalCategory A).choose
  intro ⟨h⟩
  let D := totalDerivedExtensionScalars.{u, u, u} f
  let TR := CochainComplex.DerivedTensor.canonicalDerivedTensorProduct R
  let TA := CochainComplex.DerivedTensor.canonicalDerivedTensorProduct A
  obtain ⟨_, eR, _⟩ := (derivedCategory_symmetricMonoidalCategory R).choose_spec
  obtain ⟨_, eA, _⟩ := (derivedCategory_symmetricMonoidalCategory A).choose_spec
  let t := CochainComplex.DerivedTensor.derivedExtensionScalarsTensorIso f TR.toGeneral
    TA.toGeneral D
  let unitIso := D.functor.mapIso
      (CochainComplex.DerivedTensor.monoidalUnitIsoSingleFunctorObj R) ≪≫
    derivedExtensionScalarsUnitIso f ≪≫
      (CochainComplex.DerivedTensor.monoidalUnitIsoSingleFunctorObj A).symm
  let tensorIso (X Y : DerivedCategory (ModuleCat.{u} R)) :
      D.functor.obj X ⊗ D.functor.obj Y ≅ D.functor.obj (X ⊗ Y) :=
    (eA.app (D.functor.obj X)).app (D.functor.obj Y) ≪≫ t.iso.app (X, Y) ≪≫
      D.functor.mapIso ((eR.app X).app Y).symm
  exact ⟨⟨D.functor.obj h.inv,
    tensorIso M h.inv ≪≫ D.functor.mapIso h.isoLeft ≪≫ unitIso,
    tensorIso h.inv M ≪≫ D.functor.mapIso h.isoRight ≪≫ unitIso⟩⟩

/-- Let monomorphisms in `C` split.  An object of `C` is simple if its identity is not zero and its
endomorphisms are zero or invertible. -/
theorem simple_of_endomorphism_eq_zero_or_isIso {C : Type*} [Category C] [HasZeroMorphisms C]
    [SplitMonoCategory C] (X : C) (hX : 𝟙 X ≠ 0) (h : ∀ f : X ⟶ X, f = 0 ∨ IsIso f) : Simple X := by
  refine ⟨fun {Y} f _ ↦ ⟨fun _ hz ↦ hX ?_, fun hne ↦ ?_⟩⟩
  · exact (IsIso.inv_hom_id f).symm.trans ((congrArg (inv f ≫ ·) hz).trans comp_zero)
  · have : IsSplitMono f := isSplitMono_of_mono f
    have hfr : f ≫ retraction f = 𝟙 Y := IsSplitMono.id f
    rcases h (retraction f ≫ f) with hz | _
    · exact (hne (by rw [← Category.id_comp f, ← hfr, Category.assoc, hz, comp_zero])).elim
    · have : Epi f := epi_of_epi (retraction f) f
      exact ⟨retraction f, hfr, (cancel_epi f).mp (by rw [reassoc_of% hfr, Category.comp_id])⟩

/-- For a field `k` the shifts of `k` are simple objects of `D(k)`. -/
private theorem simple_singleFunctor_obj_field (k : Type u) [Field k] (n : ℤ) :
    Simple ((DerivedCategory.singleFunctor (ModuleCat.{u} k) n).obj (ModuleCat.of k k)) := by
  let F := DerivedCategory.singleFunctor (ModuleCat.{u} k) n
  let U := ModuleCat.of k k
  apply simple_of_endomorphism_eq_zero_or_isIso
  · intro hz
    have : (𝟙 U : U ⟶ U) = 0 := F.map_injective (by simpa using hz)
    exact CategoryTheory.id_nonzero U this
  · intro f
    obtain ⟨g, rfl⟩ := F.map_surjective f
    by_cases hg : g = 0
    · exact Or.inl (by simp [hg])
    · have : IsIso g := (CategoryTheory.isIso_iff_nonzero g).mpr hg
      exact Or.inr inferInstance

/-- For a field `k` the invertible objects of `D(k)` are simple. -/
private theorem simple_of_isInvertible_field (k : Type u) [Field k]
    (M : DerivedCategory (ModuleCat.{u} k)) :
    letI := (derivedCategory_symmetricMonoidalCategory k).choose
    IsInvertible M → Simple M := by
  let := (derivedCategory_symmetricMonoidalCategory k).choose
  intro ⟨h⟩
  have := simple_singleFunctor_obj_field k 0
  have : Simple (𝟙_ (DerivedCategory (ModuleCat.{u} k))) :=
    Simple.of_iso (CochainComplex.DerivedTensor.monoidalUnitIsoSingleFunctorObj k)
  have : Simple (M ⊗ 𝟙_ (DerivedCategory (ModuleCat.{u} k))) :=
    CategoryTheory.simple_obj h.tensorLeftEquivalence.functor _
  exact Simple.of_iso (rightUnitor M).symm

/-- In a preadditive category whose monomorphisms split, a coproduct which is simple is isomorphic
to one of its summands. -/
private theorem exists_nonempty_iso_of_simple_sigma {C J : Type*} [Category C] [Preadditive C]
    (G : J → C) [HasCoproduct G] [Simple (∐ G)] : ∃ j, Nonempty (∐ G ≅ G j) := by
  classical
  obtain ⟨j, hj⟩ : ∃ j, Sigma.ι G j ≠ 0 := by
    by_contra h
    refine Simple.not_isZero (∐ G) ((IsZero.iff_id_eq_zero _).mpr (Sigma.hom_ext _ _ fun j ↦ ?_))
    rw [Category.comp_id, comp_zero]
    exact not_not.mp fun hj ↦ h ⟨j, hj⟩
  have : IsSplitMono (Sigma.ι G j) := IsSplitMono.mk' ⟨Sigma.desc (Pi.single j (𝟙 (G j))), by simp⟩
  have : IsIso (Sigma.ι G j) := isIso_of_mono_of_nonzero hj
  exact ⟨j, ⟨(asIso (Sigma.ι G j)).symm⟩⟩

/-- A vector space whose shift is a simple object of `D(k)` has dimension one. -/
private theorem finrank_eq_one_of_simple_singleFunctor_obj {k : Type u} [Field k]
    (H : ModuleCat.{u} k) (n : ℤ)
    [Simple ((DerivedCategory.singleFunctor (ModuleCat.{u} k) n).obj H)] :
    Module.finrank k H = 1 := by
  let F := DerivedCategory.singleFunctor (ModuleCat.{u} k) n
  have : F.PreservesMonomorphisms := ⟨fun {X Y} f hf ↦ by
    have hk : f.hom.ker = ⊥ := LinearMap.ker_eq_bot.mpr ((ModuleCat.mono_iff_injective f).mp hf)
    have : IsSplitMono f := IsSplitMono.mk' ⟨ModuleCat.ofHom f.hom.leftInverse,
      ModuleCat.hom_ext (LinearMap.leftInverse_comp_of_inj hk)⟩
    infer_instance⟩
  have : Simple H := F.simple_of_simple_obj H
  exact isSimpleModule_iff_finrank_eq_one.mp inferInstance

/-- For a field `k` an invertible object of `D(k)` has one cohomology module, of dimension one. -/
private theorem exists_finrank_homology_eq_ite_of_isInvertible_field (k : Type u) [Field k]
    (M : DerivedCategory (ModuleCat.{u} k)) :
    letI := (derivedCategory_symmetricMonoidalCategory k).choose
    IsInvertible M → ∃ n : ℤ, ∀ i : ℤ,
      Module.finrank k ((DerivedCategory.homologyFunctor (ModuleCat.{u} k) i).obj M) =
        if i = n then 1 else 0 := by
  let := (derivedCategory_symmetricMonoidalCategory k).choose
  intro hM
  have : Simple M := simple_of_isInvertible_field k M hM
  obtain ⟨a, b, _, ⟨e⟩⟩ := splitsAsCohomology_of_isPerfect_of_projective_homology M
    (isPerfect_of_isInvertible M hM) fun _ ↦ inferInstance
  have := Simple.of_iso e.symm
  obtain ⟨n, ⟨j⟩⟩ := exists_nonempty_iso_of_simple_sigma fun n : Set.Icc a b ↦
    (DerivedCategory.singleFunctor (ModuleCat.{u} k) n.1).obj
      ((DerivedCategory.homologyFunctor (ModuleCat.{u} k) n.1).obj M)
  refine ⟨n.1, fun i ↦ ?_⟩
  split_ifs with hi
  · subst hi
    have := Simple.of_iso (e ≪≫ j).symm
    exact finrank_eq_one_of_simple_singleFunctor_obj _ n.1
  · have := ModuleCat.isZero_iff_subsingleton.mp
      ((isZero_homology_singleFunctor_obj_of_ne _ hi).of_iso
        ((DerivedCategory.homologyFunctor (ModuleCat.{u} k) i).mapIso (e ≪≫ j)))
    exact Module.finrank_zero_of_subsingleton

/-- An invertible object is locally a shift of the ring. -/
private theorem isLocallyShiftedUnit_of_isInvertible (M : DerivedCategory (ModuleCat.{u} R)) :
    letI := (derivedCategory_symmetricMonoidalCategory R).choose
    IsInvertible M → IsLocallyShiftedUnit M := by
  let := (derivedCategory_symmetricMonoidalCategory R).choose
  intro hM
  apply isLocallyShiftedUnit_of_isPerfect_of_maximalFibre_finrank M
    (isPerfect_of_isInvertible M hM)
  intro m hm
  have : m.IsPrime := hm.isPrime
  exact exists_finrank_homology_eq_ite_of_isInvertible_field m.ResidueField _
    (isInvertible_derivedExtensionScalars (algebraMap R m.ResidueField) M hM)

/-- An idempotent `e` acts as the identity on a module with support in `D(e)`. -/
private theorem idempotent_smul_eq_self_of_support_subset (X : Type*) [AddCommGroup X] [Module R X]
    {e : R} (he : IsIdempotentElem e)
    (hsupp : Module.support R X ⊆ (PrimeSpectrum.basicOpen e : Set (PrimeSpectrum R))) (x : X) :
    e • x = x := by
  have hz : Subsingleton (LocalizedModule.Away (1 - e) X) :=
    LocalizedModule.subsingleton_iff_support_subset.mpr
      (hsupp.trans_eq (PrimeSpectrum.basicOpen_eq_zeroLocus_of_isIdempotentElem e he))
  obtain ⟨_, ⟨n, rfl⟩, hn⟩ := LocalizedModule.subsingleton_iff.mp hz x
  have hx : (1 - e) • x = 0 := by
    cases n with
    | zero =>
        have hx : x = 0 := by simpa using hn
        simp [hx]
    | succ n => simpa [he.one_sub.pow_succ_eq n] using hn
  simpa only [sub_smul, one_smul, sub_eq_zero, eq_comm] using hx

/-- A module with support in `D(e)`, for an idempotent `e`, is its own localization at `e`. -/
private theorem isLocalizedModule_id_of_idempotent_support (X : Type*) [AddCommGroup X] [Module R X]
    {e : R} (he : IsIdempotentElem e)
    (hsupp : Module.support R X ⊆ (PrimeSpectrum.basicOpen e : Set (PrimeSpectrum R))) :
    IsLocalizedModule.Away e (LinearMap.id : X →ₗ[R] X) := by
  apply IsLocalizedModule.Away.mk
  · have h : algebraMap R (Module.End R X) e = 1 := by
      ext x
      exact idempotent_smul_eq_self_of_support_subset X he hsupp x
    rw [h]
    exact isUnit_one
  · intro x
    exact ⟨0, x, by simp⟩
  · intro x y h
    exact ⟨0, by simpa using h⟩

/-- Let `e` be an idempotent and `X` a finite projective module with support in `D(e)` which has
rank one there.  Then `X = X_e`, and this is an invertible module over `R_e`. -/
private theorem invertible_baseChange_of_idempotent_support (X : Type*) [AddCommGroup X]
    [Module R X] [Module.Finite R X] [Module.Projective R X] {e : R} (he : IsIdempotentElem e)
    (hsupp : Module.support R X ⊆ (PrimeSpectrum.basicOpen e : Set (PrimeSpectrum R)))
    (hrank : ∀ p : PrimeSpectrum R, e ∉ p.asIdeal → Module.rankAtStalk X p = 1) (A : Type*)
    [CommRing A] [Algebra R A] [IsLocalization.Away e A] :
    Module.Invertible A (A ⊗[R] X) ∧ Nonempty (X ≃ₗ[R] A ⊗[R] X) := by
  have : IsLocalizedModule.Away e (LinearMap.id : X →ₗ[R] X) :=
    isLocalizedModule_id_of_idempotent_support X he hsupp
  refine ⟨Module.invertible_of_finite_projective_rankAtStalk_one (funext fun p ↦ ?_),
    ⟨IsLocalizedModule.linearEquiv (Submonoid.powers e) LinearMap.id
      (TensorProduct.mk R A X 1)⟩⟩
  rw [Module.rankAtStalk_baseChange]
  exact hrank _ ((PrimeSpectrum.localization_away_comap_range A e).le ⟨p, rfl⟩)

/-- A finite partition of the spectrum into open and closed sets is given by complete orthogonal
idempotents. -/
private theorem exists_completeOrthogonalIdempotents_of_clopen_partition {I : Type*} [Fintype I]
    (U : I → Set (PrimeSpectrum R)) (hU : ∀ i, IsClopen (U i))
    (hdisj : Pairwise (fun i j ↦ Disjoint (U i) (U j))) (hcover : ∀ p, ∃ i, p ∈ U i) :
    ∃ e : I → R, CompleteOrthogonalIdempotents e ∧
      ∀ i, U i = (PrimeSpectrum.basicOpen (e i) : Set (PrimeSpectrum R)) := by
  classical
  choose e he hUe using fun i ↦
    PrimeSpectrum.exists_idempotent_basicOpen_eq_of_isClopen (hU i)
  have hortho : OrthogonalIdempotents e := by
    refine ⟨he, fun i j hij ↦ ?_⟩
    apply PrimeSpectrum.basicOpen_injOn_isIdempotentElem ((he i).mul (he j))
      IsIdempotentElem.zero
    apply TopologicalSpace.Opens.ext
    rw [PrimeSpectrum.basicOpen_mul]
    change (PrimeSpectrum.basicOpen (e i) : Set (PrimeSpectrum R)) ∩
      (PrimeSpectrum.basicOpen (e j) : Set (PrimeSpectrum R)) = _
    rw [← hUe i, ← hUe j, Set.disjoint_iff_inter_eq_empty.mp (hdisj hij)]
    simp
  refine ⟨e, ⟨hortho, ?_⟩, hUe⟩
  apply PrimeSpectrum.basicOpen_injOn_isIdempotentElem hortho.isIdempotentElem_sum
    IsIdempotentElem.one
  apply TopologicalSpace.Opens.ext
  ext p
  change (∑ i, e i) ∉ p.asIdeal ↔ (1 : R) ∉ p.asIdeal
  simp only [Ideal.one_notMem, not_false_eq_true, iff_true]
  obtain ⟨i, hi⟩ := hcover p
  have hei : e i ∉ p.asIdeal := by
    rw [hUe i] at hi
    exact hi
  intro hs
  apply hei
  rw [← hortho.mul_sum_of_mem (Finset.mem_univ i)]
  exact p.asIdeal.mul_mem_left (e i) hs

/-- If `M` is locally a shift of the ring, then at each prime one cohomology module has rank one and
the others rank zero. -/
private theorem exists_rankAtStalk_homology_eq_ite_of_isLocallyShiftedUnit
    (M : DerivedCategory (ModuleCat.{u} R)) (hM : IsLocallyShiftedUnit M) (p : PrimeSpectrum R) :
    ∃ n : ℤ, ∀ i : ℤ,
      Module.rankAtStalk ((DerivedCategory.homologyFunctor (ModuleCat.{u} R) i).obj M) p =
        if i = n then 1 else 0 := by
  classical
  obtain ⟨f, hf, n, ⟨e⟩⟩ := hM p.asIdeal p.isPrime
  obtain ⟨q, hq⟩ : ∃ q : PrimeSpectrum (Localization.Away f),
      q.comap (algebraMap R (Localization.Away f)) = p :=
    (PrimeSpectrum.localization_away_comap_range (Localization.Away f) f).symm.le hf
  refine ⟨n, fun i ↦ ?_⟩
  let H := (DerivedCategory.homologyFunctor (ModuleCat.{u} R) i).obj M
  have := (finite_projective_homology_of_isLocallyShiftedUnit M hM i).1
  have := (finite_projective_homology_of_isLocallyShiftedUnit M hM i).2
  rw [← hq, ← Module.rankAtStalk_isBaseChange
    (LocalizedModule.isBaseChange (Submonoid.powers f) H) q]
  let j := (localizedHomologyLinearEquiv M f i).symm.trans
    (((DerivedCategory.homologyFunctor (ModuleCat.{u} (Localization.Away f)) i).mapIso
      e).toLinearEquiv)
  rw [Module.rankAtStalk_eq_of_equiv j]
  by_cases hi : i = n
  · subst i
    rw [ite_eq_left rfl]
    have : Nontrivial (Localization.Away f) := q.nontrivial
    have h := congrFun (Module.rankAtStalk_eq_of_equiv
      ((DerivedCategory.singleFunctorCompHomologyFunctorIso
        (ModuleCat.{u} (Localization.Away f)) n).app
          (ModuleCat.of (Localization.Away f) (Localization.Away f))).toLinearEquiv) q
    exact h.trans (congrFun Module.rankAtStalk_self q)
  · rw [ite_eq_right hi]
    have := ModuleCat.isZero_iff_subsingleton.mp
      (isZero_homology_singleFunctor_obj_of_ne
        (ModuleCat.of (Localization.Away f) (Localization.Away f)) hi)
    exact congrFun Module.rankAtStalk_eq_zero_of_subsingleton q

/-- The degree of the cohomology module of rank one lies in each interval outside which the
cohomology vanishes. -/
private theorem exists_rankAtStalk_homology_eq_ite_in_Icc
    (M : DerivedCategory (ModuleCat.{u} R)) (hM : IsLocallyShiftedUnit M) (a b : ℤ)
    (hvan : ∀ i, i ∉ Set.Icc a b →
      IsZero ((DerivedCategory.homologyFunctor (ModuleCat.{u} R) i).obj M))
    (p : PrimeSpectrum R) :
    ∃ n : Set.Icc a b, ∀ i : ℤ,
      Module.rankAtStalk ((DerivedCategory.homologyFunctor (ModuleCat.{u} R) i).obj M) p =
        if i = n.1 then 1 else 0 := by
  obtain ⟨n, hn⟩ := exists_rankAtStalk_homology_eq_ite_of_isLocallyShiftedUnit M hM p
  have hnI : n ∈ Set.Icc a b := by
    by_contra h
    have : Subsingleton ((DerivedCategory.homologyFunctor (ModuleCat.{u} R) n).obj M) :=
      ModuleCat.isZero_iff_subsingleton.mp (hvan n h)
    have hz := congrFun (Module.rankAtStalk_eq_zero_of_subsingleton (R := R)
      (M := (DerivedCategory.homologyFunctor (ModuleCat.{u} R) n).obj M)) p
    have ho : Module.rankAtStalk
        ((DerivedCategory.homologyFunctor (ModuleCat.{u} R) n).obj M) p = 1 := by
      simpa using hn n
    exact Nat.zero_ne_one (hz.symm.trans ho)
  exact ⟨⟨n, hnI⟩, hn⟩

/-- Let `X i` be finitely many finite projective modules of which at each prime one has rank one and
the others rank zero. Then there are complete orthogonal idempotents `e i` such that `X i` has its
support in `D(e i)` and rank one there. -/
private theorem exists_completeOrthogonalIdempotents_of_rankAtStalk {I : Type*} [Fintype I]
    [DecidableEq I] (X : I → Type*) [∀ i, AddCommGroup (X i)] [∀ i, Module R (X i)]
    [∀ i, Module.Finite R (X i)] [∀ i, Module.Projective R (X i)]
    (hrank : ∀ p : PrimeSpectrum R, ∃ n, ∀ i, Module.rankAtStalk (X i) p = if i = n then 1 else 0) :
    ∃ e : I → R, CompleteOrthogonalIdempotents e ∧
      (∀ i, Module.support R (X i) ⊆ (PrimeSpectrum.basicOpen (e i) : Set (PrimeSpectrum R))) ∧
      ∀ i (p : PrimeSpectrum R), e i ∉ p.asIdeal → Module.rankAtStalk (X i) p = 1 := by
  have (i : I) : Module.FinitePresentation R (X i) :=
    Module.finitePresentation_of_projective R (X i)
  let U (i : I) := {p : PrimeSpectrum R | Module.rankAtStalk (X i) p = 1}
  have huniq {p : PrimeSpectrum R} {n : I}
      (hn : ∀ i, Module.rankAtStalk (X i) p = if i = n then 1 else 0) {k : I}
      (hk : Module.rankAtStalk (X k) p ≠ 0) : k = n :=
    not_not.mp fun h ↦ hk ((hn k).trans (ite_eq_right h))
  obtain ⟨e, he, hUe⟩ := exists_completeOrthogonalIdempotents_of_clopen_partition U
    (fun i ↦ Module.isLocallyConstant_rankAtStalk.isClopen_fiber 1)
    (fun i j hij ↦ Set.disjoint_left.mpr fun p (hi : _ = 1) (hj : _ = 1) ↦ by
      obtain ⟨n, hn⟩ := hrank p
      exact hij ((huniq hn (by simp [hi])).trans (huniq hn (by simp [hj])).symm))
    (fun p ↦ (hrank p).imp fun n hn ↦ (hn n).trans (ite_eq_left rfl))
  refine ⟨e, he, fun i ↦ (hUe i).subset.trans' fun p hp ↦ ?_, fun i p hp ↦ (hUe i).superset hp⟩
  obtain ⟨n, hn⟩ := hrank p
  exact (hn i).trans
    (ite_eq_left (huniq hn ((Module.rankAtStalk_pos_iff_mem_support p).mpr hp).ne'))

/-- If `M` is locally a shift of the ring, then its cohomology modules are invertible over the
factors of a product decomposition of the ring. -/
private theorem hasInvertibleCohomologyDecomposition_of_isLocallyShiftedUnit
    (M : DerivedCategory (ModuleCat.{u} R)) (hM : IsLocallyShiftedUnit M) :
    HasInvertibleCohomologyDecomposition M := by
  classical
  obtain ⟨a, b, hvan, _⟩ := splitsAsCohomology_of_isLocallyShiftedUnit M hM
  let H (i : Set.Icc a b) := (DerivedCategory.homologyFunctor (ModuleCat.{u} R) i.1).obj M
  have (i : Set.Icc a b) : Module.Finite R (H i) :=
    (finite_projective_homology_of_isLocallyShiftedUnit M hM i).1
  have (i : Set.Icc a b) : Module.Projective R (H i) :=
    (finite_projective_homology_of_isLocallyShiftedUnit M hM i).2
  obtain ⟨e, he, hsupp, hrank⟩ := exists_completeOrthogonalIdempotents_of_rankAtStalk
    (fun i ↦ H i) fun p ↦ by
      obtain ⟨n, hn⟩ := exists_rankAtStalk_homology_eq_ite_in_Icc M hM a b hvan p
      exact ⟨n, fun i ↦ by simpa only [Subtype.ext_iff] using hn i.1⟩
  let A (i : Set.Icc a b) := R ⧸ Ideal.span {1 - e i}
  have (i : Set.Icc a b) : IsLocalization.Away (e i) (A i) :=
    IsLocalization.Away.quotient_of_isIdempotentElem (he.idem i)
  have hA (i : Set.Icc a b) :=
    invertible_baseChange_of_idempotent_support (H i) (he.idem i) (hsupp i) (hrank i) (A i)
  let E : R ≃+* ∀ i, A i := RingEquiv.ofBijective
    (RingHom.pi fun i ↦ Ideal.Quotient.mk (Ideal.span {1 - e i})) he.bijective_pi
  exact ⟨a, b, A, inferInstance, E, fun i ↦ ModuleCat.of (A i) (A i ⊗[R] H i), fun i ↦ (hA i).1,
    fun i ↦ ⟨(hA i).2.some.toModuleIso⟩, hvan⟩

/-- A linear map between modules with disjoint supports is zero. -/
private theorem linearMap_eq_zero_of_disjoint_support {X Y : Type*} [AddCommGroup X] [Module R X]
    [AddCommGroup Y] [Module R Y] (h : Disjoint (Module.support R X) (Module.support R Y))
    (f : X →ₗ[R] Y) : f = 0 := by
  ext x
  apply Module.eq_of_localization_maximal
    (fun p : Ideal R ↦ LocalizedModule p.primeCompl Y)
    (fun p _ ↦ LocalizedModule.mkLinearMap p.primeCompl Y)
  intro p hp
  have hzero : Subsingleton (LocalizedModule p.primeCompl X) ∨
      Subsingleton (LocalizedModule p.primeCompl Y) := by
    by_cases hx : (⟨p, hp.isPrime⟩ : PrimeSpectrum R) ∈ Module.support R X
    · exact Or.inr (Module.notMem_support_iff.mp
        (fun hy ↦ Set.disjoint_left.mp h hx hy))
    · exact Or.inl (Module.notMem_support_iff.mp hx)
  rcases hzero with hx | hy
  · have := hx
    simpa only [LocalizedModule.mkLinearMap_apply, LinearMap.zero_apply,
      LocalizedModule.map_mk, map_zero, LocalizedModule.zero_mk] using
      congrArg (LocalizedModule.map p.primeCompl f)
        (Subsingleton.elim (LocalizedModule.mk x 1) 0)
  · have := hy
    exact Subsingleton.elim _ _

/-- Let there be no nonzero linear maps between different modules `X i`.  Then the endomorphisms of
their product are the product of their endomorphisms. -/
private def piEndEquiv {I : Type*} [Fintype I] (X : I → Type*) [∀ i, AddCommGroup (X i)]
    [∀ i, Module R (X i)] (h : ∀ i j, i ≠ j → ∀ f : X i →ₗ[R] X j, f = 0) :
    (∀ i, Module.End R (X i)) ≃ₗ[R] Module.End R (∀ i, X i) := by
  classical
  refine
    { toFun := fun f ↦ LinearMap.pi (fun i ↦ (f i).comp (LinearMap.proj i))
      invFun := fun f i ↦ (LinearMap.proj i).comp (f.comp (LinearMap.single R X i))
      left_inv := ?_
      right_inv := ?_
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  · intro f
    funext i
    ext x
    simp
  · intro f
    apply LinearMap.ext
    intro x
    funext i
    change f (Pi.single i (x i)) i = f x i
    calc
      f (Pi.single i (x i)) i = ∑ j, f (Pi.single j (x j)) i := by
        symm
        apply Finset.sum_eq_single i
        · intro j _ hji
          exact LinearMap.congr_fun (h j i hji
            ((LinearMap.proj i).comp (f.comp (LinearMap.single R X j)))) (x j)
        · simp
      _ = f x i := by rw [← Finset.sum_apply, ← map_sum, Finset.univ_sum_single]

/-- The endomorphisms of an invertible module are the multiplications by scalars. -/
private def endEquivSelfOfInvertible (X : Type*) [AddCommGroup X] [Module R X]
    [Module.Invertible R X] : Module.End R X ≃ₗ[R] R :=
  (TensorProduct.lid R X).conj.symm ≪≫ₗ
    (Module.Invertible.rTensorEquiv R R
      (TensorProduct.comm R X (Module.Dual R X) ≪≫ₗ Module.Invertible.linearEquiv R X)).symm ≪≫ₗ
    LinearMap.ringLmapEquivSelf R R R

/-- The complex of the cohomology modules of `M`, with zero differentials.  Its terms reduce to
these modules. -/
private abbrev cohomologyComplex (M : DerivedCategory (ModuleCat.{u} R)) :
    CochainComplex (ModuleCat.{u} R) ℤ where
  X n := (DerivedCategory.homologyFunctor (ModuleCat.{u} R) n).obj M
  d _ _ := 0
  shape _ _ _ := rfl
  d_comp_d' _ _ _ _ _ := zero_comp

private theorem cohomologyComplex_isStrictlyGE (M : DerivedCategory (ModuleCat.{u} R))
    (a b : ℤ) (hvan : ∀ i, i ∉ Set.Icc a b →
      IsZero ((DerivedCategory.homologyFunctor (ModuleCat.{u} R) i).obj M)) :
    (cohomologyComplex M).IsStrictlyGE a :=
  (CochainComplex.isStrictlyGE_iff _ a).mpr
    (fun i hi ↦ hvan i (by simp only [Set.mem_Icc]; lia))

private theorem cohomologyComplex_isStrictlyLE (M : DerivedCategory (ModuleCat.{u} R))
    (a b : ℤ) (hvan : ∀ i, i ∉ Set.Icc a b →
      IsZero ((DerivedCategory.homologyFunctor (ModuleCat.{u} R) i).obj M)) :
    (cohomologyComplex M).IsStrictlyLE b :=
  (CochainComplex.isStrictlyLE_iff _ b).mpr
    (fun i hi ↦ hvan i (by simp only [Set.mem_Icc]; lia))

/-- An object which is locally a shift of the ring is isomorphic to the complex of its cohomology
modules. -/
private theorem nonempty_iso_cohomologyComplex (M : DerivedCategory (ModuleCat.{u} R))
    (hM : IsLocallyShiftedUnit M) :
    Nonempty (M ≅ DerivedCategory.Q.obj (cohomologyComplex M)) := by
  classical
  obtain ⟨a, b, hvan, ⟨eM⟩⟩ := splitsAsCohomology_of_isLocallyShiftedUnit M hM
  let K := cohomologyComplex M
  have := cohomologyComplex_isStrictlyGE M a b hvan
  have := cohomologyComplex_isStrictlyLE M a b hvan
  let qH (i : ℤ) :
      (DerivedCategory.homologyFunctor (ModuleCat.{u} R) i).obj (DerivedCategory.Q.obj K) ≅
        K.X i :=
    (DerivedCategory.homologyFunctorFactors _ i).app K ≪≫
      (ShortComplex.HomologyData.ofZeros (K.sc i) rfl rfl).left.homologyIso
  have hp (i : ℤ) : Module.Projective R
      ((DerivedCategory.homologyFunctor (ModuleCat.{u} R) i).obj (DerivedCategory.Q.obj K)) := by
    have := (finite_projective_homology_of_isLocallyShiftedUnit M hM i).2
    exact Module.Projective.of_equiv' (qH i).toLinearEquiv.symm
  obtain ⟨j⟩ := nonempty_iso_coproduct_singleFunctor_obj_homology (DerivedCategory.Q.obj K) a b hp
  exact ⟨eM ≪≫ (j ≪≫ Sigma.mapIso
    (fun i ↦ (DerivedCategory.singleFunctor _ i.1).mapIso (qH i.1))).symm⟩

/-- The cochains of degree zero from a bounded complex to itself are the families of endomorphisms
of its terms. -/
private def cochainZeroEquivPiEnd (K : CochainComplex (ModuleCat.{u} R) ℤ) (a b : ℤ)
    (hvan : ∀ i, i ∉ Set.Icc a b → IsZero (K.X i)) :
    CochainComplex.HomComplex.Cochain K K 0 ≃ₗ[R]
      ∀ i : Set.Icc a b, Module.End R (K.X i.1) := by
  classical
  let f : CochainComplex.HomComplex.Cochain K K 0 →ₗ[R]
      ∀ i : Set.Icc a b, Module.End R (K.X i.1) :=
    { toFun := fun z i ↦ (z.v i.1 i.1 (add_zero _)).hom
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  refine LinearEquiv.ofBijective f ⟨fun z z' h ↦ ?_, fun z ↦ ?_⟩
  · apply CochainComplex.HomComplex.Cochain.ext₀
    intro i
    by_cases hi : i ∈ Set.Icc a b
    · exact ModuleCat.hom_ext (congrFun h ⟨i, hi⟩)
    · exact (hvan i hi).eq_of_src _ _
  · let g (i : ℤ) : K.X i ⟶ K.X i :=
      if hi : i ∈ Set.Icc a b then ModuleCat.ofHom (z ⟨i, hi⟩) else 0
    have hg (i : Set.Icc a b) :
        (CochainComplex.HomComplex.Cochain.ofHoms g).v i.1 i.1 (add_zero _) =
          ModuleCat.ofHom (z i) :=
      (CochainComplex.HomComplex.Cochain.ofHoms_v g i.1).trans (dite_eq_left i.property)
    exact ⟨CochainComplex.HomComplex.Cochain.ofHoms g,
      funext fun i ↦ congrArg ModuleCat.Hom.hom (hg i)⟩

/-- If `M` is locally a shift of the ring, there are no nonzero maps between its cohomology modules
in different degrees. -/
private theorem cohomologyComplex_linearMap_eq_zero
    (M : DerivedCategory (ModuleCat.{u} R)) (hM : IsLocallyShiftedUnit M) (a b : ℤ)
    (hvan : ∀ i, i ∉ Set.Icc a b →
      IsZero ((DerivedCategory.homologyFunctor (ModuleCat.{u} R) i).obj M))
    (i j : ℤ) (hij : i ≠ j) (f : (cohomologyComplex M).X i →ₗ[R] (cohomologyComplex M).X j) :
    f = 0 := by
  have (i : ℤ) : Module.Finite R ((cohomologyComplex M).X i) :=
    (finite_projective_homology_of_isLocallyShiftedUnit M hM i).1
  have (i : ℤ) : Module.Projective R ((cohomologyComplex M).X i) :=
    (finite_projective_homology_of_isLocallyShiftedUnit M hM i).2
  apply linearMap_eq_zero_of_disjoint_support
  refine Set.disjoint_left.mpr fun p hi hj ↦ ?_
  have hi' := (Module.rankAtStalk_pos_iff_mem_support p).mpr hi
  have hj' := (Module.rankAtStalk_pos_iff_mem_support p).mpr hj
  have hrank : ∃ n : Set.Icc a b, ∀ i : ℤ,
      Module.rankAtStalk ((cohomologyComplex M).X i) p = if i = n.1 then 1 else 0 :=
    exists_rankAtStalk_homology_eq_ite_in_Icc M hM a b hvan p
  obtain ⟨n, hn⟩ := hrank
  rw [hn i] at hi'
  rw [hn j] at hj'
  have hin : i = n.1 := by split_ifs at hi' with h <;> lia
  have hjn : j = n.1 := by split_ifs at hj' with h <;> lia
  exact hij (hin.trans hjn.symm)

/-- If `M` is locally a shift of the ring, the product of its cohomology modules is an invertible
module. -/
private theorem module_invertible_pi_cohomologyComplex
    (M : DerivedCategory (ModuleCat.{u} R)) (hM : IsLocallyShiftedUnit M) (a b : ℤ)
    (hvan : ∀ i, i ∉ Set.Icc a b →
      IsZero ((DerivedCategory.homologyFunctor (ModuleCat.{u} R) i).obj M)) :
    Module.Invertible R (∀ i : Set.Icc a b, (cohomologyComplex M).X i.1) := by
  classical
  have (i : ℤ) : Module.Finite R ((cohomologyComplex M).X i) :=
    (finite_projective_homology_of_isLocallyShiftedUnit M hM i).1
  have (i : ℤ) : Module.Projective R ((cohomologyComplex M).X i) :=
    (finite_projective_homology_of_isLocallyShiftedUnit M hM i).2
  have : Module.Projective R (∀ i : Set.Icc a b, (cohomologyComplex M).X i.1) :=
    Module.Projective.of_equiv' (DFinsupp.linearEquivFunOnFintype (R := R))
  refine Module.invertible_of_finite_projective_rankAtStalk_one (funext fun p ↦ ?_)
  have hrank : ∃ n : Set.Icc a b, ∀ i : ℤ,
      Module.rankAtStalk ((cohomologyComplex M).X i) p = if i = n.1 then 1 else 0 :=
    exists_rankAtStalk_homology_eq_ite_in_Icc M hM a b hvan p
  obtain ⟨n, hn⟩ := hrank
  rw [Module.rankAtStalk_pi, finsum_eq_sum_of_fintype, Finset.sum_eq_single n]
  · simpa using hn n.1
  · intro i _ hin
    rw [hn i.1, ite_eq_right (fun h ↦ hin (Subtype.ext h))]
  · simp

private theorem isZero_homComplexR_cohomologyComplex
    (M : DerivedCategory (ModuleCat.{u} R)) (hM : IsLocallyShiftedUnit M) (a b : ℤ)
    (hvan : ∀ i, i ∉ Set.Icc a b →
      IsZero ((DerivedCategory.homologyFunctor (ModuleCat.{u} R) i).obj M))
    {n : ℤ} (hn : n ≠ 0) :
    IsZero ((CochainComplex.HomComplexR R (cohomologyComplex M) (cohomologyComplex M)).X n) := by
  apply ModuleCat.isZero_iff_subsingleton.mpr
  constructor
  intro z z'
  apply CochainComplex.HomComplex.Cochain.ext
  intro i j hij
  apply ModuleCat.hom_ext
  exact (cohomologyComplex_linearMap_eq_zero M hM a b hvan i j (by lia) _).trans
    (cohomologyComplex_linearMap_eq_zero M hM a b hvan i j (by lia) _).symm

private theorem homComplexR_cohomologyComplex_isStrictlyGE
    (M : DerivedCategory (ModuleCat.{u} R)) (hM : IsLocallyShiftedUnit M) (a b : ℤ)
    (hvan : ∀ i, i ∉ Set.Icc a b →
      IsZero ((DerivedCategory.homologyFunctor (ModuleCat.{u} R) i).obj M)) :
    (CochainComplex.HomComplexR R (cohomologyComplex M) (cohomologyComplex M)).IsStrictlyGE 0 :=
  (CochainComplex.isStrictlyGE_iff _ 0).mpr
    (fun _ _ ↦ isZero_homComplexR_cohomologyComplex M hM a b hvan (by lia))

private theorem homComplexR_cohomologyComplex_isStrictlyLE
    (M : DerivedCategory (ModuleCat.{u} R)) (hM : IsLocallyShiftedUnit M) (a b : ℤ)
    (hvan : ∀ i, i ∉ Set.Icc a b →
      IsZero ((DerivedCategory.homologyFunctor (ModuleCat.{u} R) i).obj M)) :
    (CochainComplex.HomComplexR R (cohomologyComplex M) (cohomologyComplex M)).IsStrictlyLE 0 :=
  (CochainComplex.isStrictlyLE_iff _ 0).mpr
    (fun _ _ ↦ isZero_homComplexR_cohomologyComplex M hM a b hvan (by lia))

/-- If `M` is locally a shift of the ring, the complex of homomorphisms from its cohomology complex
to itself is isomorphic to the ring. -/
private theorem nonempty_homComplexR_cohomologyComplex_iso_unit
    (M : DerivedCategory (ModuleCat.{u} R)) (hM : IsLocallyShiftedUnit M) (a b : ℤ)
    (hvan : ∀ i, i ∉ Set.Icc a b →
      IsZero ((DerivedCategory.homologyFunctor (ModuleCat.{u} R) i).obj M)) :
    Nonempty (CochainComplex.HomComplexR R (cohomologyComplex M) (cohomologyComplex M) ≅
      𝟙_ (CochainComplex (ModuleCat.{u} R) ℤ)) := by
  classical
  let K := cohomologyComplex M
  let V := ∀ i : Set.Icc a b, K.X i.1
  have : Module.Invertible R V := module_invertible_pi_cohomologyComplex M hM a b hvan
  let S := CochainComplex.HomComplexR R K K
  have := homComplexR_cohomologyComplex_isStrictlyGE M hM a b hvan
  have := homComplexR_cohomologyComplex_isStrictlyLE M hM a b hvan
  let e0 : S.X 0 ≅ ModuleCat.of R R :=
    ((cochainZeroEquivPiEnd K a b hvan) ≪≫ₗ
      piEndEquiv (fun i : Set.Icc a b ↦ K.X i.1)
        (fun i j hij ↦ cohomologyComplex_linearMap_eq_zero M hM a b hvan i.1 j.1
          (fun h ↦ hij (Subtype.ext h))) ≪≫ₗ
      endEquivSelfOfInvertible V).toModuleIso
  obtain ⟨L, ⟨eS⟩⟩ := S.exists_iso_single 0
  let eL := singleObjIsoOfXIso eS e0
  exact ⟨eS ≪≫ (CochainComplex.singleFunctor (ModuleCat.{u} R) 0).mapIso eL⟩

/-- Let `K` be a bounded complex of finite projective modules whose complex of endomorphisms is
isomorphic to the ring.  Then there is a complex `N` with `K ⊗ N` isomorphic to the ring, and `K`
and `N` are K-flat. -/
private theorem exists_kFlat_nonempty_tensor_iso_unit (K : CochainComplex (ModuleCat.{u} R) ℤ)
    (a b : ℤ) [K.IsStrictlyGE a] [K.IsStrictlyLE b]
    (hK : ∀ i, Module.Finite R (K.X i) ∧ Module.Projective R (K.X i))
    (e : CochainComplex.HomComplexR R K K ≅ 𝟙_ (CochainComplex (ModuleCat.{u} R) ℤ)) :
    ∃ N : CochainComplex (ModuleCat.{u} R) ℤ, K.KFlat ∧ N.KFlat ∧
      Nonempty (K ⊗ N ≅ 𝟙_ (CochainComplex (ModuleCat.{u} R) ℤ)) := by
  obtain ⟨N, p, ⟨aN, bN, _, _⟩, _⟩ :=
    (CochainComplex.LeftDual.exactPairing_iff_bounded_finiteProjective R).2 K
      ⟨a, b, inferInstance, inferInstance⟩ hK
  have (i : ℤ) : Module.Projective R (K.X i) := (hK i).2
  have (i : ℤ) : Module.Projective R (N.X i) :=
    ((CochainComplex.LeftDual.exactPairing_iff_bounded_finiteProjective R).1 K N p).2.2.2.1 i |>.2
  obtain ⟨eH, _, _⟩ := CochainComplex.LeftDual.tensorLeftDualIsoHomComplex K N p
  exact ⟨N, CochainComplex.KFlat.kFlat_of_flat K b, CochainComplex.KFlat.kFlat_of_flat N bN,
    ⟨eH K ≪≫ e⟩⟩

/-- An object which is locally a shift of the ring is invertible. -/
private theorem isInvertible_of_isLocallyShiftedUnit (M : DerivedCategory (ModuleCat.{u} R))
    (hM : IsLocallyShiftedUnit M) :
    letI := (derivedCategory_symmetricMonoidalCategory R).choose
    IsInvertible M := by
  let := (derivedCategory_symmetricMonoidalCategory R).choose
  let := (derivedCategory_symmetricMonoidalCategory R).choose_spec.choose
  obtain ⟨a, b, hvan, _⟩ := splitsAsCohomology_of_isLocallyShiftedUnit M hM
  let K := cohomologyComplex M
  have := cohomologyComplex_isStrictlyGE M a b hvan
  have := cohomologyComplex_isStrictlyLE M a b hvan
  obtain ⟨eS⟩ := nonempty_homComplexR_cohomologyComplex_iso_unit M hM a b hvan
  obtain ⟨N, hK, hN, ⟨eN⟩⟩ := exists_kFlat_nonempty_tensor_iso_unit K a b
    (finite_projective_homology_of_isLocallyShiftedUnit M hM) eS
  obtain ⟨eM⟩ := nonempty_iso_cohomologyComplex M hM
  let t := (derivedCategory_symmetricMonoidalCategory R).choose_spec.choose_spec.choose
  let e : M ⊗ DerivedCategory.Q.obj N ≅ 𝟙_ (DerivedCategory (ModuleCat.{u} R)) :=
    tensorIso eM (Iso.refl _) ≪≫
      ((t.app (DerivedCategory.Q.obj K)).app (DerivedCategory.Q.obj N)) ≪≫
      (CochainComplex.DerivedTensor.canonicalDerivedTensorProduct R).comparison K N hK hN ≪≫
      DerivedCategory.Q.mapIso eN ≪≫
      ((DerivedCategory.singleFunctorIsoCompQ (ModuleCat.{u} R) 0).app
        (ModuleCat.of R R)).symm ≪≫
      (CochainComplex.DerivedTensor.monoidalUnitIsoSingleFunctorObj R).symm
  exact ⟨⟨DerivedCategory.Q.obj N, e, (β_ (DerivedCategory.Q.obj N) M) ≪≫ e⟩⟩

/-- An object `M` of `D(R)` is invertible if and only if it is locally a shift of the ring.  An
invertible object is perfect and the direct sum of its cohomology modules; these are finite
projective, and invertible over the factors of a finite product decomposition of the ring. -/
@[stacks 0FNT]
theorem isInvertible_iff_locallyShiftedUnit (M : DerivedCategory (ModuleCat.{u} R)) :
    let derivedMonoidal := (derivedCategory_symmetricMonoidalCategory R).choose
    letI := derivedMonoidal
    (MonoidalCategory.IsInvertible M ↔ IsLocallyShiftedUnit M) ∧
      (MonoidalCategory.IsInvertible M →
        DCAG.Perfect.IsPerfect M ∧
          SplitsAsCohomology M ∧
          (∀ n : ℤ,
            Module.Finite R
                ((DerivedCategory.homologyFunctor (ModuleCat.{u} R) n).obj M) ∧
              Module.Projective R
                ((DerivedCategory.homologyFunctor (ModuleCat.{u} R) n).obj M)) ∧
          HasInvertibleCohomologyDecomposition M) := by
  intro derivedMonoidal
  let := derivedMonoidal
  refine ⟨⟨isLocallyShiftedUnit_of_isInvertible M,
    isInvertible_of_isLocallyShiftedUnit M⟩, fun hM ↦ ?_⟩
  have hlocal := isLocallyShiftedUnit_of_isInvertible M hM
  exact ⟨isPerfect_of_isInvertible M hM,
    splitsAsCohomology_of_isLocallyShiftedUnit M hlocal,
    finite_projective_homology_of_isLocallyShiftedUnit M hlocal,
    hasInvertibleCohomologyDecomposition_of_isLocallyShiftedUnit M hlocal⟩

end DerivedCategory.Invertible

end

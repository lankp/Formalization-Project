/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/RelativelyPerfect/Representative.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, proofs, docstrings.
-/
module

public import Preliminaries.DerivedCategories.DerivedCategory.QuasiIsoFromDerivedIso
public import Preliminaries.ModulesOnSites.Sheaf.Abelian
public import Preliminaries.MoreOnAlgebra.HomComplex.Linear
public import Preliminaries.MoreOnAlgebra.RelativelyPerfect.CochainBaseChange
public import Preliminaries.MoreOnAlgebra.RelativelyPerfect.Criterion
public import Preliminaries.MoreOnAlgebra.RelativelyPerfect.Tensor
import Preliminaries.CohomologyOfSheaves.Modules.AlternatingCechModuleFlat
import Preliminaries.MoreOnAlgebra.PseudoCoherent.Basic
import Preliminaries.MoreOnAlgebra.TorAmplitude.GlobalDimension

/-!
# Complexes that compute derived Hom after every base change

Let `R → A` be flat, `K` a pseudo-coherent complex of `A`-modules and `L` a complex of finite Tor
dimension over `R`. There are a bounded above complex `P` of finite free modules isomorphic to `K`
in `D(A)` and a bounded complex `F` of modules flat over `R` isomorphic to `L`. The complex
`Hom(P, F)` is bounded below, has terms flat over `R` and computes derived Hom, also after every
base change of `R`.

That the base changes of `P` and `F` are the derived base changes of `K` and `L` is in
`Preliminaries.MoreOnAlgebra.RelativelyPerfect.RepresentativeBaseChange`.

## Main definitions

* `DCAG.RelativelyPerfect.IsCanonicalHomComplexBaseChangeIso`: an isomorphism of the base change of
  a Hom complex with the Hom complex of the base changes is the canonical one

## Main results

* `DCAG.RelativelyPerfect.exists_homComplex_representation`: the statement above

## Implementation notes

The Tor amplitude is that of `DCAG.TorAmplitude.FaithfullyFlat.HasTorAmplitude`, for which the ring
and the modules have the same universe. So `R` is lifted to the universe of the modules.

## References

* [Stacks Project, Tag 0E1U](https://stacks.math.columbia.edu/tag/0E1U)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open scoped ChangeOfRings TensorProduct

namespace DCAG.RelativelyPerfect

open DCAG.PseudoCoherence

universe u v w uR uA uM uB

/-- An isomorphism of the base change of `Hom(P, F)` with the Hom complex of the base changes is the
canonical one: it sends `a ⊗ z` to the cochain `b ⊗ x ↦ ab ⊗ z(x)`. -/
def IsCanonicalHomComplexBaseChangeIso
    {A : Type u} {A' : Type v} [CommRing A] [CommRing A'] (f : A →+* A')
    (P F : CochainComplex (ModuleCat.{w} A) ℤ)
    (e : ((ModuleCat.extendScalars.{u, v, w} f).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj (CochainComplex.HomComplexR A P F) ≅
      CochainComplex.HomComplexR A'
        (((ModuleCat.extendScalars.{u, v, w} f).mapHomologicalComplex
          (ComplexShape.up ℤ)).obj P)
        (((ModuleCat.extendScalars.{u, v, w} f).mapHomologicalComplex
          (ComplexShape.up ℤ)).obj F)) : Prop :=
  ∀ (n p q : ℤ) (hpq : p + n = q) (a b : A')
    (z : CochainComplex.HomComplex.Cochain P F n) (x : P.X p),
    (((e.hom.f n).hom (a ⊗ₜ[A, f] z)).v p q hpq).hom (b ⊗ₜ[A, f] x) =
      (a * b) ⊗ₜ[A, f] ((z.v p q hpq).hom x)

attribute [local instance] HasDerivedCategory.standard

/-- A pseudo-coherent complex has a quasi-isomorphism from a bounded above complex of finite free
modules. -/
@[sga "6 II 2.3.2" "b)"]
private lemma exists_boundedAbove_finiteFree_of_pseudoCoherentFrom
    {A : Type u} [CommRing A] (K : CochainComplex (ModuleCat.{v} A) ℤ)
    (hK : ∀ m : ℤ, IsPseudoCoherentFrom (DerivedCategory.Q.obj K) m) :
    ∃ (P : CochainComplex (ModuleCat.{v} A) ℤ) (d : ℤ) (π : P ⟶ K),
      P.IsStrictlyLE d ∧
      (∀ i : ℤ, Module.Finite A (P.X i) ∧ Module.Free A (P.X i)) ∧ QuasiIso π := by
  obtain ⟨P, hP, ⟨e⟩⟩ := (pseudoCoherent_iff_all (DerivedCategory.Q.obj K)).mpr hK
  obtain ⟨d, hd⟩ := hP.upperBound
  have := hd
  have hff (i : ℤ) : Module.Finite A (P.X i) ∧ Module.Free A (P.X i) := hP.finiteFree i
  have (i : ℤ) : Module.Free A (P.X i) := (hff i).2
  have (i : ℤ) : Projective (P.X i) := inferInstance
  obtain ⟨π, hπ⟩ := CochainComplex.exists_quasiIso_of_derived_iso P K d e
  exact ⟨P, d, π, hd, hff, hπ⟩

/-- If `P` vanishes above `d` and `F` vanishes below `a`, then `Hom(P, F)` vanishes below `a - d`.
-/
private lemma homComplexR_isStrictlyGE
    {A : Type u} [CommRing A] (P F : CochainComplex (ModuleCat.{v} A) ℤ)
    (d a : ℤ) [P.IsStrictlyLE d] [F.IsStrictlyGE a] :
    (CochainComplex.HomComplexR A P F).IsStrictlyGE (a - d) := by
  apply (CochainComplex.isStrictlyGE_iff _ _).mpr
  intro n hn
  apply ModuleCat.isZero_iff_subsingleton.mpr
  refine ⟨fun x y ↦ ?_⟩
  apply CochainComplex.HomComplex.Cochain.ext
  intro p q hpq
  by_cases hp : d < p
  · exact (P.isZero_of_isStrictlyLE d p hp).eq_of_src _ _
  · exact (F.isZero_of_isStrictlyGE a q (by lia)).eq_of_tgt _ _

/-- The homomorphisms from a finite free to a finitely presented module form a finitely presented
module. -/
private lemma hom_finitePresentation_of_finiteFree
    {A : Type u} [CommRing A] (M N : ModuleCat.{v} A)
    [Module.Finite A M] [Module.Free A M] [Module.FinitePresentation A N] :
    Module.FinitePresentation A (M ⟶ N) := by
  let := Module.Free.ChooseBasisIndex.fintype A M
  let e := (Module.Free.chooseBasis A M).constr A (M' := N)
  exact Module.FinitePresentation.of_equiv
    (e.trans (ModuleCat.homLinearEquiv (M := M) (N := N)).symm)

/-- If `P` has finite free terms and `F` is bounded with finitely presented terms, then `Hom(P, F)`
has finitely presented terms. -/
private lemma homComplexR_finitePresentation
    {A : Type u} [CommRing A] (P F : CochainComplex (ModuleCat.{v} A) ℤ)
    (a b n : ℤ) [F.IsStrictlyGE a] [F.IsStrictlyLE b]
    [∀ i, Module.Finite A (P.X i)] [∀ i, Module.Free A (P.X i)]
    [∀ i, Module.FinitePresentation A (F.X i)] :
    Module.FinitePresentation A ((CochainComplex.HomComplexR A P F).X n) := by
  let := finite_homCochain_support n a b
  let (t : {t : CochainComplex.HomComplex.Triplet n // a ≤ t.q ∧ t.q ≤ b}) :
      Module.FinitePresentation A (P.X t.val.p ⟶ F.X t.val.q) :=
    hom_finitePresentation_of_finiteFree _ _
  exact Module.FinitePresentation.of_equiv (homCochainRestrict P F n a b).symm

/-- The homomorphisms from a finite free `A`-module to an `A`-module that is flat over `R` form a
module flat over `R`. -/
private lemma hom_flat_of_finiteFree
    {R : Type w} {A : Type u} [CommRing R] [CommRing A] (f : R →+* A)
    (M N : ModuleCat.{v} A) [Module.Finite A M] [Module.Free A M]
    [Module.Flat R ((ModuleCat.restrictScalars f).obj N)] :
    Module.Flat R ((ModuleCat.restrictScalars f).obj (ModuleCat.of A (M ⟶ N))) := by
  let := Module.Free.ChooseBasisIndex.fintype A M
  let e := ((Module.Free.chooseBasis A M).constr A (M' := N)).trans
    (ModuleCat.homLinearEquiv (M := M) (N := N)).symm
  let eR := ((ModuleCat.restrictScalars f).mapIso e.toModuleIso).toLinearEquiv
  have : Module.Flat R ((ModuleCat.restrictScalars f).obj
      (ModuleCat.of A (Module.Free.ChooseBasisIndex A M → N))) := by
    change Module.Flat R (Module.Free.ChooseBasisIndex A M →
      ((ModuleCat.restrictScalars f).obj N))
    exact DCAG.Cech.flat_pi_of_finite _
  exact Module.Flat.of_linearEquiv eR.symm

/-- If `P` has finite free terms and `F` is bounded with terms flat over `R`, then `Hom(P, F)` has
terms flat over `R`. -/
private lemma homComplexR_flat
    {R : Type w} {A : Type u} [CommRing R] [CommRing A] (f : R →+* A)
    (P F : CochainComplex (ModuleCat.{v} A) ℤ) (a b n : ℤ)
    [F.IsStrictlyGE a] [F.IsStrictlyLE b]
    [∀ i, Module.Finite A (P.X i)] [∀ i, Module.Free A (P.X i)]
    [∀ i, Module.Flat R ((ModuleCat.restrictScalars f).obj (F.X i))] :
    Module.Flat R ((ModuleCat.restrictScalars f).obj
      ((CochainComplex.HomComplexR A P F).X n)) := by
  let := finite_homCochain_support n a b
  let e := ((ModuleCat.restrictScalars f).mapIso
    (homCochainRestrict P F n a b).toModuleIso).toLinearEquiv
  let (t : {t : CochainComplex.HomComplex.Triplet n // a ≤ t.q ∧ t.q ≤ b}) :
      Module.Flat R ((ModuleCat.restrictScalars f).obj
        (ModuleCat.of A (P.X t.val.p ⟶ F.X t.val.q))) :=
    hom_flat_of_finiteFree f _ _
  have : Module.Flat R ((ModuleCat.restrictScalars f).obj (ModuleCat.of A
      ((t : {t : CochainComplex.HomComplex.Triplet n // a ≤ t.q ∧ t.q ≤ b}) →
        (P.X t.val.p ⟶ F.X t.val.q)))) := by
    change Module.Flat R
      ((t : {t : CochainComplex.HomComplex.Triplet n // a ≤ t.q ∧ t.q ≤ b}) →
        ((ModuleCat.restrictScalars f).obj
          (ModuleCat.of A (P.X t.val.p ⟶ F.X t.val.q))))
    exact DCAG.Cech.flat_pi_of_finite _
  exact Module.Flat.of_linearEquiv e

open scoped ModuleCat.Algebra

attribute [local instance] CochainComplex.HomComplex.Cochain.isScalarTower

/-- The base change of cochains sends `a ⊗ z` to the cochain `b ⊗ x ↦ ab ⊗ z(x)`. -/
lemma homCochainBaseChange_tmul
    {A : Type u} {B : Type v} [CommRing A] [CommRing B] (f : A →+* B)
    (P F : CochainComplex (ModuleCat.{w} A) ℤ) (n p q : ℤ) (hpq : p + n = q)
    (a b : B) (z : CochainComplex.HomComplex.Cochain P F n) (x : P.X p) :
    (((homCochainBaseChange f P F n) (a ⊗ₜ[A, f] z)).v p q hpq).hom
        (b ⊗ₜ[A, f] x) = (a * b) ⊗ₜ[A, f] ((z.v p q hpq).hom x) := by
  let := f.toAlgebra
  simp only [homCochainBaseChange]
  change ((a • (z.map (ModuleCat.extendScalars f))).v p q hpq).hom
    (b ⊗ₜ[A] x) = _
  change a • (b ⊗ₜ[A] (z.v p q hpq).hom x) = _
  exact TensorProduct.smul_tmul' a b _

/-- There is at most one canonical isomorphism for the base change of a Hom complex. -/
private lemma canonicalHomComplexBaseChangeIso_unique
    {A : Type u} {B : Type v} [CommRing A] [CommRing B] (f : A →+* B)
    (P F : CochainComplex (ModuleCat.{w} A) ℤ)
    (e₁ e₂ : ((ModuleCat.extendScalars.{u, v, w} f).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj (CochainComplex.HomComplexR A P F) ≅
      CochainComplex.HomComplexR B
        (((ModuleCat.extendScalars.{u, v, w} f).mapHomologicalComplex
          (ComplexShape.up ℤ)).obj P)
        (((ModuleCat.extendScalars.{u, v, w} f).mapHomologicalComplex
          (ComplexShape.up ℤ)).obj F))
    (h₁ : IsCanonicalHomComplexBaseChangeIso f P F e₁)
    (h₂ : IsCanonicalHomComplexBaseChangeIso f P F e₂) : e₁ = e₂ := by
  let := f.toAlgebra
  apply Iso.ext
  apply HomologicalComplex.hom_ext
  intro n
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro t
  induction t using TensorProduct.inductionOn with
  | add t t' ht ht' =>
    exact (map_add _ _ _).trans ((congrArg₂ (· + ·) ht ht').trans (map_add _ _ _).symm)
  | tmul a z =>
    apply CochainComplex.HomComplex.Cochain.ext
    intro p q hpq
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro t
    induction t using TensorProduct.inductionOn with
    | add t t' ht ht' =>
    exact (map_add _ _ _).trans ((congrArg₂ (· + ·) ht ht').trans (map_add _ _ _).symm)
    | tmul b x =>
      exact (h₁ n p q hpq a b z x).trans (h₂ n p q hpq a b z x).symm

/-- If `P` has finite free terms and `F` is bounded, there is exactly one canonical isomorphism for
the base change of `Hom(P, F)`. -/
private lemma existsUnique_canonicalHomComplexBaseChangeIso
    {A : Type u} {B : Type v} [CommRing A] [CommRing B] (f : A →+* B)
    (P F : CochainComplex (ModuleCat.{w} A) ℤ) (a b : ℤ)
    [F.IsStrictlyGE a] [F.IsStrictlyLE b]
    [∀ i, Module.Finite A (P.X i)] [∀ i, Module.Free A (P.X i)] :
    ∃! e : ((ModuleCat.extendScalars.{u, v, w} f).mapHomologicalComplex (.up ℤ)).obj
        (CochainComplex.HomComplexR A P F) ≅
      CochainComplex.HomComplexR B
        (((ModuleCat.extendScalars.{u, v, w} f).mapHomologicalComplex (.up ℤ)).obj P)
        (((ModuleCat.extendScalars.{u, v, w} f).mapHomologicalComplex (.up ℤ)).obj F),
      IsCanonicalHomComplexBaseChangeIso f P F e := by
  have (n : ℤ) : IsIso ((homComplexBaseChange f P F).f n) :=
    (ConcreteCategory.isIso_iff_bijective _).mpr
      (homCochainBaseChange_bijective f P F a b n)
  have : IsIso (homComplexBaseChange f P F) :=
    HomologicalComplex.Hom.isIso_of_components _
  refine ⟨asIso (homComplexBaseChange f P F), ?_, ?_⟩
  · exact homCochainBaseChange_tmul f P F
  · intro e he
    exact canonicalHomComplexBaseChangeIso_unique f P F e _ he
      (homCochainBaseChange_tmul f P F)

/-- If `P` is bounded above with free terms, the Hom complex of the base changes of `P` and `F`
computes derived Hom. -/
private lemma homComplex_baseChange_represents_RHom
    {A : Type u} {B : Type v} [CommRing A] [CommRing B] (f : A →+* B)
    (P F : CochainComplex (ModuleCat.{w} A) ℤ) (d n : ℤ)
    [P.IsStrictlyLE d] [∀ i, Module.Free A (P.X i)] :
    let P' := ((ModuleCat.extendScalars.{u, v, w} f).mapHomologicalComplex (.up ℤ)).obj P
    let F' := ((ModuleCat.extendScalars.{u, v, w} f).mapHomologicalComplex (.up ℤ)).obj F
    Function.Bijective
      (fun (z : CochainComplex.HomComplex.CohomologyClass P' F' n) ↦
        DerivedCategory.Qh.map
          (CochainComplex.HomComplex.CohomologyClass.homAddEquiv z)) := by
  let := f.toAlgebra
  let Ext := (ModuleCat.extendScalars.{u, v, w} f).mapHomologicalComplex (.up ℤ)
  have (i : ℤ) : Module.Free B ((Ext.obj P).X i) := by
    change Module.Free B (B ⊗[A] (P.X i))
    infer_instance
  have (i : ℤ) : Projective ((Ext.obj P).X i) := inferInstance
  exact homComplex_represents_RHom (Ext.obj P) (Ext.obj F) d n

/-- A quasi-isomorphism preserves and reflects the vanishing of the cohomology in each degree. -/
private lemma isZero_homology_iff_of_quasiIso {C : Type*} [Category C] [Abelian C]
    {P L : CochainComplex C ℤ} (π : P ⟶ L) [QuasiIso π] (i : ℤ) :
    IsZero (P.homology i) ↔ IsZero (L.homology i) :=
  have : IsIso (HomologicalComplex.homologyMap π i) :=
    (quasiIsoAt_iff_isIso_homologyMap _ i).1 inferInstance
  (asIso (HomologicalComplex.homologyMap π i)).isZero_iff

/-- Let `P` be K-flat and quasi-isomorphic to a complex of Tor amplitude in `[a, b]`. The cohomology
of the complexes `P ⊗ M` vanishes outside `[a, b]`. -/
private lemma termwise_torAmplitude_of_quasiIso {R : Type u} [CommRing R]
    (P L : CochainComplex (ModuleCat.{u} R) ℤ) (π : P ⟶ L) [QuasiIso π] (hP : P.KFlat)
    (a b : ℤ) (hL : DCAG.TorAmplitude.FaithfullyFlat.HasTorAmplitude L a b) :
    DCAG.TorAmplitude.Termwise.HasTorAmplitudeIn P a b := by
  intro M i hi
  have hkf : (DCAG.TorAmplitude.FaithfullyFlat.projResComplex M).KFlat :=
    DCAG.TorAmplitude.kFlat_of_isStrictlyLE_projective
      (ProjectiveResolution.of M).cochainComplex 0 inferInstance
  have : QuasiIso ((tensorRight (DCAG.TorAmplitude.FaithfullyFlat.projResComplex M)).map
    π) :=
    DCAG.TorAmplitude.quasiIso_tensorRight_map hkf π
  refine (PseudoCoherence.derivedTensorHomologyIsoTermwise P hP M i).isZero_iff.1 ?_
  exact (isZero_homology_iff_of_quasiIso
    ((tensorRight (DCAG.TorAmplitude.FaithfullyFlat.projResComplex M)).map π) i).2
    (hL M i hi)

/-- A complex of Tor amplitude in `[a, b]` has cohomology in the degrees `[a, b]` only. -/
private lemma isZero_homology_of_torAmplitude {R : Type u} [CommRing R]
    (K : CochainComplex (ModuleCat.{u} R) ℤ) (a b : ℤ)
    (hK : DCAG.TorAmplitude.FaithfullyFlat.HasTorAmplitude K a b) (i : ℤ) (hi : i < a ∨ b <
      i) :
    IsZero (K.homology i) :=
  (hK (ModuleCat.of R R) i hi).of_iso
    (DCAG.TorAmplitude.derivedTensorHomologyUnitIso R K i).symm

/-- The cohomology of a complex vanishes if that of its restriction of scalars does. -/
private lemma isZero_homology_of_restrictScalars
    {R : Type u} {A : Type v} [CommRing R] [CommRing A] (f : R →+* A)
    (P : CochainComplex (ModuleCat.{max u v} A) ℤ) (i : ℤ)
    (h : IsZero (((ModuleCat.restrictScalars f).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj P |>.homology i)) :
    IsZero (P.homology i) := by
  rw [← HomologicalComplex.exactAt_iff_isZero_homology, HomologicalComplex.exactAt_iff]
  exact ((P.sc i).exact_map_iff_of_faithful (ModuleCat.restrictScalars f)).mp
    ((HomologicalComplex.exactAt_iff_isZero_homology _ i).mpr h)

/-- Let `P` be a bounded above complex of `A`-modules that are flat over `R`, and quasi-isomorphic
to a complex `L` of Tor amplitude in `[a, b]` over `R`. The complex `τ^{≥ a} P` is bounded, has
terms flat over `R` and is isomorphic to `L` in `D(A)`. -/
private lemma exists_bounded_flat_of_boundedAbove_flat
    {R : Type (max u w)} {A : Type u} [CommRing R] [CommRing A] [Algebra R A]
    (P L : CochainComplex (ModuleCat.{max u w} A) ℤ) (a b d : ℤ) [P.IsStrictlyLE d]
    (hflat : ∀ i, Module.Flat R
      ((ModuleCat.restrictScalars (algebraMap R A)).obj (P.X i)))
    (π : P ⟶ L) [QuasiIso π]
    (hL : DCAG.TorAmplitude.FaithfullyFlat.HasTorAmplitude
      (((ModuleCat.restrictScalars (algebraMap R A)).mapHomologicalComplex (.up ℤ)).obj L) a b) :
    (P.truncGE a).IsStrictlyLE d ∧
      (∀ i, Module.Flat R ((ModuleCat.restrictScalars (algebraMap R A)).obj
        ((P.truncGE a).X i))) ∧
      Nonempty (DerivedCategory.Q.obj (P.truncGE a) ≅ DerivedCategory.Q.obj L) := by
  let U := ModuleCat.restrictScalars (algebraMap R A)
  let PR : CochainComplex (ModuleCat.{max u w} R) ℤ :=
    (U.mapHomologicalComplex (ComplexShape.up ℤ)).obj P
  let LR : CochainComplex (ModuleCat.{max u w} R) ℤ :=
    (U.mapHomologicalComplex (ComplexShape.up ℤ)).obj L
  let πR : PR ⟶ LR := (U.mapHomologicalComplex (ComplexShape.up ℤ)).map π
  have : PR.IsStrictlyLE d := inferInstance
  have hPRflat : ∀ n : ℤ, Module.Flat R (PR.X n) := hflat
  have : ∀ n : ℤ, Module.Flat R (PR.X n) := hPRflat
  have hPRkflat : PR.KFlat :=
    (CochainComplex.KFlat.kFlat_of_flat PR d)
  have htor : DCAG.TorAmplitude.Termwise.HasTorAmplitudeIn PR a b :=
    termwise_torAmplitude_of_quasiIso PR LR πR hPRkflat a b hL
  have : Module.Flat R (cokernel (U.map (P.d (a - 1) a)) : ModuleCat.{max u w} R) :=
    DCAG.TorAmplitude.Termwise.cokernel_flat_of_termwise_torAmplitude PR a b hPRflat htor
  have hGE : P.IsGE a := by
    refine PseudoCoherence.isGE_of_restrictScalars (algebraMap R A) P a fun i hi ↦ ?_
    have hLz : IsZero (LR.homology i) :=
      isZero_homology_of_torAmplitude LR a b hL i (Or.inl hi)
    exact (isZero_homology_iff_of_quasiIso πR i).2 hLz
  have := hGE
  exact ⟨PseudoCoherence.truncGE_isStrictlyLE P a d,
    PseudoCoherence.flat_restrictScalars_truncGE_X.{max u w, u, w} (algebraMap R A) P a hflat,
    ⟨(asIso (DerivedCategory.Q.map (P.πTruncGE a))).symm ≪≫
      asIso (DerivedCategory.Q.map π)⟩⟩

/-- A complex of finite Tor dimension over `R` is isomorphic in `D(A)` to a bounded complex of
`A`-modules that are flat over `R`. -/
private lemma exists_bounded_flat_of_finiteTorDimension
    {R : Type (max u w)} {A : Type u} [CommRing R] [CommRing A] [Algebra R A] [Module.Flat R A]
    (L : CochainComplex (ModuleCat.{max u w} A) ℤ) (a b : ℤ)
    (hL : DCAG.TorAmplitude.FaithfullyFlat.HasTorAmplitude
      (((ModuleCat.restrictScalars (algebraMap R A)).mapHomologicalComplex (.up ℤ)).obj L) a b) :
    ∃ F : CochainComplex (ModuleCat.{max u w} A) ℤ,
      (∃ d : ℤ, F.IsStrictlyGE a ∧ F.IsStrictlyLE d) ∧
      (∀ i, Module.Flat R ((ModuleCat.restrictScalars (algebraMap R A)).obj (F.X i))) ∧
      Nonempty (DerivedCategory.Q.obj F ≅ DerivedCategory.Q.obj L) := by
  let U := ModuleCat.restrictScalars (algebraMap R A)
  let LR : CochainComplex (ModuleCat.{max u w} R) ℤ :=
    (U.mapHomologicalComplex (ComplexShape.up ℤ)).obj L
  have hbounded : ∃ M : ℤ, ∀ n : ℤ, M ≤ n → IsZero (L.homology n) := by
    exact ⟨b + 1, fun n hn ↦ isZero_homology_of_restrictScalars _ L n
      (isZero_homology_of_torAmplitude LR a b hL n (Or.inr (by lia)))⟩
  obtain ⟨d, ⟨P⟩⟩ := CochainComplex.exists_projectiveResolutionLE L hbounded
  have := P.boundedAbove
  have := P.quasiIso
  have hflat : ∀ i, Module.Flat R (U.obj (P.complex.X i)) := by
    intro i
    have := P.projective i
    have : Module.Flat A (P.complex.X i) := inferInstance
    exact PseudoCoherence.flat_restrictScalars (P.complex.X i)
  obtain ⟨hLE, hf, e⟩ := exists_bounded_flat_of_boundedAbove_flat P.complex L a b d hflat P.α hL
  exact ⟨P.complex.truncGE a, ⟨d, inferInstance, hLE⟩, hf, e⟩

/-- A pseudo-coherent complex of finite Tor dimension over `R` is isomorphic in `D(A)` to a bounded
complex of finitely presented `A`-modules that are flat over `R`. -/
private lemma exists_bounded_flat_finitePresentation_of_pseudoCoherentFrom
    {R : Type (max u w)} {A : Type u} [CommRing R] [CommRing A] [Algebra R A] [Module.Flat R A]
    (L : CochainComplex (ModuleCat.{max u w} A) ℤ) (a b : ℤ)
    (hL : DCAG.TorAmplitude.FaithfullyFlat.HasTorAmplitude
      (((ModuleCat.restrictScalars (algebraMap R A)).mapHomologicalComplex (.up ℤ)).obj L) a b)
    (hpseudo : ∀ m : ℤ, IsPseudoCoherentFrom (DerivedCategory.Q.obj L) m) :
    ∃ F : CochainComplex (ModuleCat.{max u w} A) ℤ,
      (∃ d : ℤ, F.IsStrictlyGE a ∧ F.IsStrictlyLE d) ∧
      (∀ i, Module.Flat R ((ModuleCat.restrictScalars (algebraMap R A)).obj (F.X i))) ∧
      (∀ i, Module.FinitePresentation A (F.X i)) ∧
      Nonempty (DerivedCategory.Q.obj F ≅ DerivedCategory.Q.obj L) := by
  obtain ⟨P, d, π, hd, hP, hπ⟩ :=
    exists_boundedAbove_finiteFree_of_pseudoCoherentFrom L hpseudo
  have := hd
  have := hπ
  have hflat : ∀ i, Module.Flat R
      ((ModuleCat.restrictScalars (algebraMap R A)).obj (P.X i)) := by
    intro i
    have := (hP i).2
    have : Module.Flat A (P.X i) := Module.Flat.of_free
    exact PseudoCoherence.flat_restrictScalars (P.X i)
  obtain ⟨hLE, hf, e⟩ := exists_bounded_flat_of_boundedAbove_flat P L a b d hflat π hL
  exact ⟨P.truncGE a, ⟨d, inferInstance, hLE⟩, hf,
    PseudoCoherence.finitePresentation_truncGE_X P hP a, e⟩

/-- A complex `L` of finite Tor dimension over `R` is isomorphic in `D(A)` to a bounded complex of
`A`-modules that are flat over `R`, with finitely presented terms if `L` is pseudo-coherent. -/
private lemma exists_bounded_flat_with_finitePresentation
    {R : Type (max u w)} {A : Type u} [CommRing R] [CommRing A] [Algebra R A] [Module.Flat R A]
    (L : CochainComplex (ModuleCat.{max u w} A) ℤ) (a b : ℤ)
    (hL : DCAG.TorAmplitude.FaithfullyFlat.HasTorAmplitude
      (((ModuleCat.restrictScalars (algebraMap R A)).mapHomologicalComplex (.up ℤ)).obj L) a b) :
    ∃ F : CochainComplex (ModuleCat.{max u w} A) ℤ,
      (∃ d : ℤ, F.IsStrictlyGE a ∧ F.IsStrictlyLE d) ∧
      (∀ i, Module.Flat R ((ModuleCat.restrictScalars (algebraMap R A)).obj (F.X i))) ∧
      Nonempty (DerivedCategory.Q.obj F ≅ DerivedCategory.Q.obj L) ∧
      ((∀ m : ℤ, IsPseudoCoherentFrom (DerivedCategory.Q.obj L) m) →
        ∀ i, Module.FinitePresentation A (F.X i)) := by
  classical
  by_cases h : ∀ m : ℤ, IsPseudoCoherentFrom (DerivedCategory.Q.obj L) m
  · obtain ⟨F, hb, hf, hp, he⟩ :=
      exists_bounded_flat_finitePresentation_of_pseudoCoherentFrom L a b hL h
    exact ⟨F, hb, hf, he, fun _ ↦ hp⟩
  · obtain ⟨F, hb, hf, he⟩ := exists_bounded_flat_of_finiteTorDimension L a b hL
    exact ⟨F, hb, hf, he, fun hp ↦ (h hp).elim⟩

/-- Let `R → A` be flat, `K` a pseudo-coherent complex and `L` a complex of finite Tor dimension
over `R`. There are a bounded above complex `P` of finite free modules isomorphic to `K` in `D(A)`
and a bounded complex `F` of `A`-modules flat over `R` isomorphic to `L`, such that `Hom(P, F)` is
bounded below, has terms flat over `R` and computes derived Hom. For every `R → R'`, the base change
of `Hom(P, F)` to `A ⊗_R R'` is canonically the Hom complex of the base changes, and this computes
derived Hom. If `A` is finitely presented over `R` and `L` is pseudo-coherent, the terms of `F` and
of `Hom(P, F)` are finitely presented.

This is the existence of the complexes in Stacks 0E1U. The full statement is
`DCAG.RelativelyPerfect.relativeHomComplex_represents_RHom`. -/
theorem exists_homComplex_representation
    (R : Type uR) (A : Type uA) [CommRing R] [CommRing A] [Algebra R A] [Module.Flat R A]
    (K L : CochainComplex (ModuleCat.{max uR uA uM} A) ℤ) :
    letI : HasDerivedCategory (ModuleCat.{max uR uA uM} R) :=
      HasDerivedCategory.standard (ModuleCat.{max uR uA uM} R)
    letI : HasDerivedCategory (ModuleCat.{max uR uA uM} A) :=
      HasDerivedCategory.standard (ModuleCat.{max uR uA uM} A)
    (∀ m : ℤ, IsPseudoCoherentFrom ((DerivedCategory.Q).obj K) m) →
    (∃ a b : ℤ,
      DCAG.TorAmplitude.FaithfullyFlat.HasTorAmplitude
        (((ModuleCat.restrictScalars
          ((algebraMap R A).comp
            (ULift.ringEquiv : ULift.{max uA uM} R ≃+* R).toRingHom)).mapHomologicalComplex
              (.up ℤ)).obj L)
        a b) →
    ∃ (P F : CochainComplex (ModuleCat.{max uR uA uM} A) ℤ)
      (_eP : (DerivedCategory.Q).obj P ≅ (DerivedCategory.Q).obj K)
      (_eF : (DerivedCategory.Q).obj F ≅ (DerivedCategory.Q).obj L),
      (∃ d : ℤ, P.IsStrictlyLE d) ∧
      (∀ i : ℤ, Module.Finite A (P.X i) ∧ Module.Free A (P.X i)) ∧
      (∃ a b : ℤ, F.IsStrictlyGE a ∧ F.IsStrictlyLE b) ∧
      (∀ i : ℤ, Module.Flat R
        ((ModuleCat.restrictScalars (algebraMap R A)).obj (F.X i))) ∧
      (∃ c : ℤ, (CochainComplex.HomComplexR A P F).IsStrictlyGE c) ∧
      (∀ i : ℤ, Module.Flat R
        ((ModuleCat.restrictScalars (algebraMap R A)).obj
          ((CochainComplex.HomComplexR A P F).X i))) ∧
      (∀ n : ℤ, Function.Bijective
        (fun (z : CochainComplex.HomComplex.CohomologyClass P F n) ↦
          DerivedCategory.Qh.map
            (CochainComplex.HomComplex.CohomologyClass.homAddEquiv z))) ∧
      (∀ (R' : Type uB) [CommRing R'] [Algebra R R'],
        let A' := A ⊗[R] R'
        let f : A →+* A' := Algebra.TensorProduct.includeLeftRingHom
        let Ext := (ModuleCat.extendScalars.{uA, max uA uB, max uR uA uM} f).mapHomologicalComplex
          (ComplexShape.up ℤ)
        let P' := Ext.obj P
        let F' := Ext.obj F
        let E' := Ext.obj (CochainComplex.HomComplexR A P F)
        letI : HasDerivedCategory (ModuleCat.{max uR uA uM uB} A') :=
          HasDerivedCategory.standard (ModuleCat.{max uR uA uM uB} A')
        ∃! e : E' ≅ CochainComplex.HomComplexR A' P' F',
          IsCanonicalHomComplexBaseChangeIso f P F e ∧
            ∀ n : ℤ,
              IsIso (HomologicalComplex.homologyMap e.hom n) ∧
                Function.Bijective
                  (fun (z : CochainComplex.HomComplex.CohomologyClass P' F' n) ↦
                    DerivedCategory.Qh.map
                      (CochainComplex.HomComplex.CohomologyClass.homAddEquiv z))) ∧
      (Algebra.FinitePresentation R A →
        (∀ m : ℤ, IsPseudoCoherentFrom (DerivedCategory.Q.obj L) m) →
        (∀ i : ℤ, Module.FinitePresentation A (F.X i)) ∧
          ∀ n : ℤ,
            Module.FinitePresentation A ((CochainComplex.HomComplexR A P F).X n)) := by
  intro hK ⟨a, b, hL⟩
  let : Algebra (ULift.{max uA uM} R) A := ULift.algebra' R A
  have : Module.Flat (ULift.{max uA uM} R) A := Module.Flat.ulift_left_iff.mpr inferInstance
  obtain ⟨P, d, πK, hd, hP, _⟩ := exists_boundedAbove_finiteFree_of_pseudoCoherentFrom K hK
  obtain ⟨F, ⟨c, hGE, hLE⟩, hFlift, ⟨eF⟩, hfp⟩ :=
    exists_bounded_flat_with_finitePresentation.{uA, max uR uM} (R := ULift.{max uA uM} R) L a b hL
  have hF (i : ℤ) : Module.Flat R ((ModuleCat.restrictScalars (algebraMap R A)).obj (F.X i)) :=
    Module.Flat.ulift_left_iff.1 (show Module.Flat (ULift.{max uA uM} R)
      ((ModuleCat.restrictScalars (algebraMap R A)).obj (F.X i)) from hFlift i)
  have (i : ℤ) : Module.Finite A (P.X i) := (hP i).1
  have (i : ℤ) : Module.Free A (P.X i) := (hP i).2
  refine ⟨P, F, asIso (DerivedCategory.Q.map πK), eF, ⟨d, hd⟩, hP, ⟨a, c, hGE, hLE⟩, hF,
    ⟨a - d, homComplexR_isStrictlyGE P F d a⟩,
    fun i ↦ homComplexR_flat (algebraMap R A) P F a c i,
    fun n ↦ homComplex_represents_RHom P F d n, fun R' _ _ ↦ ?_, fun _ hpseudo ↦ ?_⟩
  · obtain ⟨e, he, huniq⟩ := existsUnique_canonicalHomComplexBaseChangeIso
      (Algebra.TensorProduct.includeLeftRingHom : A →+* A ⊗[R] R') P F a c
    exact ⟨e, ⟨he, fun n ↦ ⟨inferInstance, homComplex_baseChange_represents_RHom _ P F d n⟩⟩,
      fun e' he' ↦ huniq e' he'.1⟩
  · have := hfp hpseudo
    exact ⟨this, fun n ↦ homComplexR_finitePresentation P F a c n⟩

end DCAG.RelativelyPerfect

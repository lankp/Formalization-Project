/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/DerivedTilde/AffinePseudoCoherentDerivedHom.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
names, docstrings and proofs.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.AffineDerivedHom.PerfectSource
public import Preliminaries.CohomologyOfSheaves.Sites.Cohomology.StrictlyPerfect.BoundedAboveHomComparison
public import Preliminaries.DerivedCategories.ComponentIso
public import Preliminaries.DerivedCategories.Resolution.InjectiveResolution
public import Preliminaries.DerivedCategories.Resolution.ProjectiveResolution.KProjective
public import Preliminaries.MoreOnAlgebra.Homology.PseudoCoherent
public import Preliminaries.SitesAndSheaves.GlobalSections
import Preliminaries.Tags.StacksAttribute

/-!
# Derived internal Hom of associated complexes on an affine scheme

Let `R` be a commutative ring, `K` pseudo-coherent and `L` bounded below in `D(R)`. The derived
internal Hom of the associated objects `K̃` and `L̃` of `D(𝒪_{Spec R})` is associated with
`RHom_R(K, L)`, naturally in `K` and `L`. For a bounded above complex of finite free modules and a
bounded below complex the internal Hom complexes correspond degree by degree, since each degree is a
finite product.

## Main definitions

* `AlgebraicGeometry.affinePseudoCoherentDerivedSheafHomIso`: the isomorphism.

## Main results

* `AlgebraicGeometry.affinePseudoCoherentDerivedSheafHomIso_natural_left`: it is natural in `K`.

## References

* [Stacks Project, Tag 0A6H](https://stacks.math.columbia.edu/tag/0A6H)
* [Stacks Project, Tag 08I5](https://stacks.math.columbia.edu/tag/08I5)
* [Stacks Project, Tag 0A66](https://stacks.math.columbia.edu/tag/0A66)
* [Stacks Project, Tag 01I8](https://stacks.math.columbia.edu/tag/01I8)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open CochainComplex.HomComplex

attribute [local instance] HasDerivedCategory.standard
attribute [local instance] DCAG.AffineTilde.preservesFiniteColimits_tildeFunctor

universe u

namespace AlgebraicGeometry

/-! ### Notation -/

/-- The category of `𝒪_{Spec R}`-modules in which the internal Hom complex is defined. -/
private abbrev SpecHomModules (R : CommRingCat.{u}) :=
  DCAG.SheafOfModules.StructureSheafModules.{u} (Spec R).sheaf

/-- The functor `M ↦ M̃` to this category. -/
private abbrev tildeH (R : CommRingCat.{u}) : ModuleCat.{u} R ⥤ SpecHomModules R :=
  tilde.functor R

/-- The functor `M ↦ M̃` is additive. -/
private instance tildeH_additive (R : CommRingCat.{u}) : (tildeH R).Additive :=
  inferInstanceAs (tilde.functor R).Additive

/-- The functor `M ↦ M̃` is left exact. -/
private instance tildeH_preservesFiniteLimits (R : CommRingCat.{u}) :
    PreservesFiniteLimits (tildeH R) :=
  AlgebraicGeometry.tilde.preservesFiniteLimits R

/-- The functor `M ↦ M̃` is right exact. -/
private instance tildeH_preservesFiniteColimits (R : CommRingCat.{u}) :
    PreservesFiniteColimits (tildeH R) :=
  DCAG.AffineTilde.preservesFiniteColimits_tildeFunctor R

/-- The complex associated with a complex of modules. -/
private abbrev tildeHC (R : CommRingCat.{u}) :
    CochainComplex (ModuleCat.{u} R) ℤ ⥤ CochainComplex (SpecHomModules R) ℤ :=
  (tildeH R).mapHomologicalComplex (ComplexShape.up ℤ)

/-- The functor `M ↦ M̃`, followed by restriction to the open set `Spec R`. -/
private abbrev tildeOverTop (R : CommRingCat.{u}) :=
  tildeH R ⋙ SheafOfModules.overFunctor (DCAG.SheafOfModules.Tensor.ringSheaf (specSite R).O)
    (⊤ : (specSite R).C)

/-- The functor `tildeOverTop` is additive. -/
private noncomputable local instance tildeOverTop_additive (R : CommRingCat.{u}) :
    (tildeOverTop R).Additive :=
  ⟨by intros; exact tildeOverTop_map_add R _ _⟩

/-- The functor `tildeOverTop` is fully faithful. -/
private def fullyFaithfulTildeOverTopSite (R : CommRingCat.{u}) :
    (tildeOverTop R).FullyFaithful :=
  fullyFaithfulTildeOverTop R

/-! ### Terms of a sheafified finite free complex are finite free summands -/

/-- The sheaf associated with a finite free module is a direct summand of a finite free sheaf. -/
private lemma tildeObj_isFiniteFreeSummand (R : CommRingCat.{u}) (M : ModuleCat.{u} R)
    (hM : DCAG.PseudoCoherence.IsFiniteFree M) :
    RingedSite.IsFiniteFreeSummand (specSite R) ((tildeH R).obj M) := by
  classical
  have : Module.Finite R M := hM.1
  have : Module.Free R M := hM.2
  let _ : Fintype (Module.Free.ChooseBasisIndex R M) :=
    Module.Free.ChooseBasisIndex.fintype R M
  set I := Module.Free.ChooseBasisIndex R M with hI
  set n := Fintype.card I with hn
  let b : Module.Basis (ULift.{u} (Fin n)) R M :=
    (Module.Free.chooseBasis R M).reindex ((Fintype.equivFin I).trans Equiv.ulift.symm)
  let e : (tildeH R).obj M ≅ SheafOfModules.free.{u} (ULift.{u} (Fin n)) :=
    (tilde.functor R).mapIso b.repr.toModuleIso ≪≫ tildeFinsupp (R := R) (ULift.{u} (Fin n))
  exact RingedSite.isFiniteFreeSummand_of_retract_free (specSite R)
    (ULift.{u} (Fin n)) (Retract.ofIso e)

/-- A finite free module is projective. -/
private lemma projective_of_isFiniteFree {R : CommRingCat.{u}} {M : ModuleCat.{u} R}
    (hM : DCAG.PseudoCoherence.IsFiniteFree M) : Projective M := by
  have := hM.2
  infer_instance

/-- If a complex is zero above `b`, then so is the associated complex. -/
private lemma tildeHC_isZero_of_isStrictlyLE (R : CommRingCat.{u})
    (E : CochainComplex (ModuleCat.{u} R) ℤ) (b : ℤ) (hE : E.IsStrictlyLE b) :
    ∀ i : ℤ, b < i → IsZero (((tildeHC R).obj E).X i) := by
  intro i hi
  exact (tildeH R).map_isZero (E.isZero_of_isStrictlyLE b i hi)

/-- If a complex is zero below `a`, then so is the associated complex. -/
private lemma tildeHC_isZero_of_isStrictlyGE (R : CommRingCat.{u})
    (J : CochainComplex (ModuleCat.{u} R) ℤ) (a : ℤ) (hJ : J.IsStrictlyGE a) :
    ∀ i : ℤ, i < a → IsZero (((tildeHC R).obj J).X i) := by
  intro i hi
  exact (tildeH R).map_isZero (J.isZero_of_isStrictlyGE a i hi)

/-! ### Each term of the internal Hom complex is an associated sheaf -/

/-- `Hom(M, N) = 0` if `M = 0` or `N = 0`. -/
private lemma moduleHomObject_isZero (R : CommRingCat.{u}) (M N : ModuleCat.{u} R)
    (h : IsZero M ∨ IsZero N) : IsZero (ModuleCat.of R (M ⟶ N)) := by
  apply ModuleCat.isZero_iff_subsingleton.mpr
  refine ⟨fun f g ↦ ?_⟩
  rcases h with hM | hN
  · exact hM.eq_of_src f g
  · exact hN.eq_of_tgt f g

/-- A product of objects that are zero outside a finite set is the product over this set. -/
private noncomputable def piIsoFiniteSupport {C : Type*} [Category C]
    [HasProducts C] [HasZeroMorphisms C] {ι : Type*}
    (A : ι → C) (s : Finset ι) (hzero : ∀ i, i ∉ s → IsZero (A i)) :
    (∏ᶜ A) ≅ ∏ᶜ (fun i : {i // i ∈ s} ↦ A i) := by
  classical
  refine ⟨Pi.lift (fun i ↦ Pi.π A i.1),
    Pi.lift (fun i ↦ if hi : i ∈ s then
      Pi.π (fun j : {j // j ∈ s} ↦ A j) ⟨i, hi⟩ else
      (hzero i hi).from_ _), ?_, ?_⟩
  · apply Pi.hom_ext
    intro i
    by_cases hi : i ∈ s
    · simp [hi]
    · exact (hzero i hi).eq_of_tgt _ _
  · apply Pi.hom_ext
    intro i
    simp

/-- The module `Hom(E^{-q}, J^{n-q})` is zero if `E` is zero in the degrees `> b`, `J` is zero in
the degrees `< a`, and `q ∉ [-b, n - a]`. -/
private lemma isZero_homObject_of_notMem_Icc (R : CommRingCat.{u})
    (E J : CochainComplex (ModuleCat.{u} R) ℤ) (a b : ℤ) (hE : E.IsStrictlyLE b)
    (hJ : J.IsStrictlyGE a) (n q : ℤ) (hq : q ∉ Finset.Icc (-b) (n - a)) :
    IsZero (ModuleCat.of R (E.X (-q) ⟶ J.X (n - q))) := by
  rw [Finset.mem_Icc] at hq
  refine moduleHomObject_isZero R _ _ ?_
  by_cases h : -b ≤ q
  · exact Or.inr (J.isZero_of_isStrictlyGE a (n - q) (by lia))
  · exact Or.inl (E.isZero_of_isStrictlyLE b (-q) (by lia))

/-- For a bounded above complex `E` of finite free modules and a bounded below complex `J`, the
internal Hom complex of the associated complexes is in each degree associated with that of
`Hom(E, J)`. -/
private noncomputable def affineHomDegreeTildeIso (R : CommRingCat.{u})
    (E J : CochainComplex (ModuleCat.{u} R) ℤ) (a b : ℤ)
    (hE : E.IsStrictlyLE b) (hJ : J.IsStrictlyGE a)
    (hfree : ∀ i : ℤ, DCAG.PseudoCoherence.IsFiniteFree (E.X i)) (n : ℤ) :
    (RingedSite.sheafHomComplex (specSite R) ((tildeHC R).obj E)
        ((tildeHC R).obj J)).obj.X n ≅
      (tildeH R).obj ((CochainComplex.HomComplexR R E J).X n) := by
  classical
  let A : ℤ → ModuleCat.{u} R := fun q ↦ ModuleCat.of R (E.X (-q) ⟶ J.X (n - q))
  have hs := isZero_homObject_of_notMem_Icc R E J a b hE hJ n
  have hs' : ∀ q : ℤ, q ∉ Finset.Icc (-b) (n - a) → IsZero ((tildeH R).obj (A q)) :=
    fun q hq ↦ (tildeH R).map_isZero (hs q hq)
  have hterms : ∀ q : ℤ,
      RingedSite.internalHomSheaf (specSite R) (((tildeHC R).obj E).X (-q))
          (((tildeHC R).obj J).X (n - q)) ≅ (tildeH R).obj (A q) := by
    intro q
    have : Module.Finite R (E.X (-q)) := (hfree (-q)).1
    have : Module.Free R (E.X (-q)) := (hfree (-q)).2
    have : Module.FinitePresentation R (E.X (-q)) :=
      Module.finitePresentation_of_projective R (E.X (-q))
    exact affineInternalHomTildeIso R (E.X (-q)) (J.X (n - q))
  refine ((RingedSite.homDegreeIsLimit (specSite R) ((tildeHC R).obj E)
        ((tildeHC R).obj J) n).conePointUniqueUpToIso
      (limit.isLimit (Discrete.functor (fun q : ℤ ↦
        RingedSite.internalHomSheaf (specSite R) (((tildeHC R).obj E).X (-q))
          (((tildeHC R).obj J).X (n - q)))))) ≪≫ ?_
  refine Pi.mapIso hterms ≪≫ ?_
  refine piIsoFiniteSupport (fun q ↦ (tildeH R).obj (A q)) _ hs' ≪≫ ?_
  refine (PreservesProduct.iso (tildeH R) (fun i : {i // i ∈ Finset.Icc (-b) (n - a)} ↦ A i)).symm
    ≪≫ ?_
  refine (tildeH R).mapIso (piIsoFiniteSupport A _ hs).symm ≪≫ ?_
  exact (tildeH R).mapIso (ModuleCat.piIsoPi A ≪≫
    (cochainFamilyLinearEquiv E J n).symm.toModuleIso)

/-- For `E` and `J` as above, each term of the internal Hom complex is associated with its module of
global sections. -/
private lemma isIso_fromTildeΓ_sheafHomComplex (R : CommRingCat.{u})
    (E J : CochainComplex (ModuleCat.{u} R) ℤ) (a b : ℤ)
    (hE : E.IsStrictlyLE b) (hJ : J.IsStrictlyGE a)
    (hfree : ∀ i : ℤ, DCAG.PseudoCoherence.IsFiniteFree (E.X i)) (n : ℤ) :
    IsIso (Scheme.Modules.fromTildeΓ
      ((RingedSite.sheafHomComplex (specSite R) ((tildeHC R).obj E)
        ((tildeHC R).obj J)).obj.X n)) :=
  AlgebraicGeometry.isIso_fromTildeΓ_iff.mpr
    ⟨(CochainComplex.HomComplexR R E J).X n,
      ⟨(affineHomDegreeTildeIso R E J a b hE hJ hfree n).symm⟩⟩

/-! ### The complex-level affine comparison -/

/-- For `E` and `J` as above, the isomorphism of the internal Hom complex in degree `n` with the
sheaf associated with `Hom^n(E, J)`, given by global sections. -/
private noncomputable def affineHomCanonicalDegreeIso (R : CommRingCat.{u})
    (E J : CochainComplex (ModuleCat.{u} R) ℤ) (a b : ℤ)
    (hE : E.IsStrictlyLE b) (hJ : J.IsStrictlyGE a)
    (hfree : ∀ i : ℤ, DCAG.PseudoCoherence.IsFiniteFree (E.X i)) (n : ℤ) :
    (RingedSite.sheafHomComplex (specSite R) ((tildeHC R).obj E)
        ((tildeHC R).obj J)).obj.X n ≅
      (tildeH R).obj ((CochainComplex.HomComplexR R E J).X n) :=
  haveI := isIso_fromTildeΓ_sheafHomComplex R E J a b hE hJ hfree n
  (asIso (Scheme.Modules.fromTildeΓ
      ((RingedSite.sheafHomComplex (specSite R) ((tildeHC R).obj E)
        ((tildeHC R).obj J)).obj.X n))).symm ≪≫
    (tildeH R).mapIso (affineHomSectionsLinearEquiv R E J n).toModuleIso

/-- The inverse of `affineHomCanonicalDegreeIso` maps the global section given by a cochain `α` to
the cochain with components `α̃^{p,q}`. -/
private lemma affineHomCanonicalDegreeIso_inv_sections (R : CommRingCat.{u})
    (E J : CochainComplex (ModuleCat.{u} R) ℤ) (a b : ℤ)
    (hE : E.IsStrictlyLE b) (hJ : J.IsStrictlyGE a)
    (hfree : ∀ i : ℤ, DCAG.PseudoCoherence.IsFiniteFree (E.X i))
    (n p q : ℤ) (hpq : p + n = q) (α : Cochain E J n) :
    ((RingedSite.sheafHomComplex (specSite R) ((tildeHC R).obj E)
        ((tildeHC R).obj J)).sectionsEquiv (⊤ : Opens (PrimeSpectrum.Top R)) n
      (((affineHomCanonicalDegreeIso R E J a b hE hJ hfree n).inv).val.app (op ⊤)
        (tilde.toOpen ((CochainComplex.HomComplexR R E J).X n) ⊤ α))).v p q hpq =
      (tildeOverTop R).map (α.v p q hpq) := by
  have hc := congrArg (fun k : (CochainComplex.HomComplexR R E J).X n ⟶
      moduleSpecΓFunctor.obj
        ((RingedSite.sheafHomComplex (specSite R) ((tildeHC R).obj E)
          ((tildeHC R).obj J)).obj.X n) ↦ k α)
    (tilde_adjunction_unit_map_counit (R := R)
      ((RingedSite.sheafHomComplex (specSite R) ((tildeHC R).obj E)
        ((tildeHC R).obj J)).obj.X n)
      (affineHomSectionsLinearEquiv R E J n).toModuleIso.inv)
  have he : affineHomSectionsLinearMap R E J n
      (((affineHomCanonicalDegreeIso R E J a b hE hJ hfree n).inv).val.app (op ⊤)
        (tilde.toOpen ((CochainComplex.HomComplexR R E J).X n) ⊤ α)) = α := by
    change affineHomSectionsLinearEquiv R E J n _ = α
    convert (affineHomSectionsLinearEquiv R E J n).apply_symm_apply α using 1
    exact congrArg (affineHomSectionsLinearEquiv R E J n) hc
  have hv : (fullyFaithfulTildeOverTopSite R).preimage
      (((RingedSite.sheafHomComplex (specSite R) ((tildeHC R).obj E)
        ((tildeHC R).obj J)).sectionsEquiv (⊤ : Opens (PrimeSpectrum.Top R)) n
        (((affineHomCanonicalDegreeIso R E J a b hE hJ hfree n).inv).val.app (op ⊤)
          (tilde.toOpen ((CochainComplex.HomComplexR R E J).X n) ⊤ α))).v p q hpq) =
      α.v p q hpq :=
    (affineHomSectionsLinearMap_v R E J n p q hpq _).symm.trans
      (congrArg (fun z : Cochain E J n ↦ z.v p q hpq) he)
  exact ((fullyFaithfulTildeOverTopSite R).map_preimage _).symm.trans
    (congrArg (fun f ↦ (tildeOverTop R).map f) hv)

/-- Two morphisms from the complex associated with a Hom complex to an internal Hom complex are
equal if they agree on the global sections given by cochains. -/
private lemma tildeHomComplex_hom_ext (R : CommRingCat.{u})
    (E J : CochainComplex (ModuleCat.{u} R) ℤ) {P Q : CochainComplex (ModuleCat.{u} R) ℤ}
    (φ ψ : (tildeHC R).obj (CochainComplex.HomComplexR R P Q) ⟶
      (RingedSite.sheafHomComplex (specSite R) ((tildeHC R).obj E) ((tildeHC R).obj J)).obj)
    (h : ∀ (n : ℤ) (α : (CochainComplex.HomComplexR R P Q).X n) (p q : ℤ) (hpq : p + n = q),
      ((RingedSite.sheafHomComplex (specSite R) ((tildeHC R).obj E)
          ((tildeHC R).obj J)).sectionsEquiv (⊤ : Opens (PrimeSpectrum.Top R)) n
        ((φ.f n).val.app (op ⊤) (tilde.toOpen ((CochainComplex.HomComplexR R P Q).X n) ⊤ α))).v
          p q hpq =
      ((RingedSite.sheafHomComplex (specSite R) ((tildeHC R).obj E)
          ((tildeHC R).obj J)).sectionsEquiv (⊤ : Opens (PrimeSpectrum.Top R)) n
        ((ψ.f n).val.app (op ⊤) (tilde.toOpen ((CochainComplex.HomComplexR R P Q).X n) ⊤ α))).v
          p q hpq) :
    φ = ψ := by
  ext n : 1
  apply tildeHom_ext_globalSections R
  intro α
  apply (RingedSite.SheafHomComplex.sectionsEquiv
    (RingedSite.sheafHomComplex (specSite R) ((tildeHC R).obj E) ((tildeHC R).obj J))
    (⊤ : Opens (PrimeSpectrum.Top R)) n).injective
  apply Cochain.ext
  intro p q hpq
  exact h n α p q hpq

/-- For `E` and `J` as above, the internal Hom complex of the associated complexes is associated
with `Hom^•(E, J)`. -/
private noncomputable def affineHomComplexIso (R : CommRingCat.{u})
    (E J : CochainComplex (ModuleCat.{u} R) ℤ) (a b : ℤ)
    (hE : E.IsStrictlyLE b) (hJ : J.IsStrictlyGE a)
    (hfree : ∀ i : ℤ, DCAG.PseudoCoherence.IsFiniteFree (E.X i)) :
    (RingedSite.sheafHomComplex (specSite R) ((tildeHC R).obj E)
        ((tildeHC R).obj J)).obj ≅
      (tildeHC R).obj (CochainComplex.HomComplexR R E J) :=
  (tildeΓComplexIso R _
      (fun n ↦ isIso_fromTildeΓ_sheafHomComplex R E J a b hE hJ hfree n)).symm ≪≫
    (tildeHC R).mapIso (affineHomSectionsComplexIso R E J)

/-- The inverse of `affineHomComplexIso` maps the global section given by a cochain `α` to the
cochain with components `α̃^{p,q}`. -/
private lemma affineHomComplexIso_inv_toOpen (R : CommRingCat.{u})
    (E J : CochainComplex (ModuleCat.{u} R) ℤ) (a b : ℤ)
    (hE : E.IsStrictlyLE b) (hJ : J.IsStrictlyGE a)
    (hfree : ∀ i : ℤ, DCAG.PseudoCoherence.IsFiniteFree (E.X i))
    (n p q : ℤ) (hpq : p + n = q) (α : Cochain E J n) :
    ((RingedSite.sheafHomComplex (specSite R) ((tildeHC R).obj E)
        ((tildeHC R).obj J)).sectionsEquiv (⊤ : Opens (PrimeSpectrum.Top R)) n
      (((affineHomComplexIso R E J a b hE hJ hfree).inv.f n).val.app (op ⊤)
        (tilde.toOpen ((CochainComplex.HomComplexR R E J).X n) ⊤ α))).v p q hpq =
      (tildeOverTop R).map (α.v p q hpq) :=
  affineHomCanonicalDegreeIso_inv_sections R E J a b hE hJ hfree n p q hpq α

/-! ### Naturality of the complex-level comparison -/

/-- The morphism of sheaves associated with `φ : M ⟶ N` sends the global section of `x` to that of
`φ(x)`. -/
private lemma tildeH_map_app_toOpen (R : CommRingCat.{u}) {M N : ModuleCat.{u} R} (φ : M ⟶ N)
    (x : M) : (((tildeH R).map φ).val.app (op ⊤)) (tilde.toOpen M ⊤ x) =
      tilde.toOpen N ⊤ (φ.hom x) :=
  ConcreteCategory.congr_hom (tilde.toOpen_map_app φ ⊤) x

/-- The isomorphism `affineHomComplexIso` is natural in both variables. -/
private lemma affineHomComplexIso_inv_naturality (R : CommRingCat.{u})
    (E E' J J' : CochainComplex (ModuleCat.{u} R) ℤ) (a b a' b' : ℤ)
    (hE : E.IsStrictlyLE b) (hJ : J.IsStrictlyGE a)
    (hfree : ∀ i : ℤ, DCAG.PseudoCoherence.IsFiniteFree (E.X i))
    (hE' : E'.IsStrictlyLE b') (hJ' : J'.IsStrictlyGE a')
    (hfree' : ∀ i : ℤ, DCAG.PseudoCoherence.IsFiniteFree (E'.X i))
    (f : E' ⟶ E) (g : J ⟶ J') :
    (tildeHC R).map (DCAG.HomComplex.TensorHomMap.map E E' J J' f g) ≫
        (affineHomComplexIso R E' J' a' b' hE' hJ' hfree').inv =
      (affineHomComplexIso R E J a b hE hJ hfree).inv ≫
        RingedSite.homMap (specSite R) ((tildeHC R).map f) ((tildeHC R).map g) := by
  apply tildeHomComplex_hom_ext R E' J' (P := E) (Q := J)
  intro n α p q hpq
  let s := (RingedSite.sheafHomComplex (specSite R) ((tildeHC R).obj E')
    ((tildeHC R).obj J')).sectionsEquiv (⊤ : Opens (PrimeSpectrum.Top R)) n
  let φ := (DCAG.HomComplex.TensorHomMap.map E E' J J' f g).f n
  change (s (((affineHomComplexIso R E' J' a' b' hE' hJ' hfree').inv.f n).val.app (op ⊤)
      (((tildeH R).map φ).val.app (op ⊤) (tilde.toOpen _ ⊤ α)))).v p q hpq =
    (s (((RingedSite.homMap (specSite R) ((tildeHC R).map f) ((tildeHC R).map g)).f n).val.app
      (op ⊤) (((affineHomComplexIso R E J a b hE hJ hfree).inv.f n).val.app (op ⊤)
        (tilde.toOpen _ ⊤ α)))).v p q hpq
  rw [tildeH_map_app_toOpen]
  trans (tildeOverTop R).map (f.f p) ≫ (tildeOverTop R).map (α.v p q hpq) ≫
    (tildeOverTop R).map (g.f q)
  · refine (affineHomComplexIso_inv_toOpen R E' J' a' b' hE' hJ' hfree' n p q hpq _).trans ?_
    refine (congrArg (fun h ↦ (tildeOverTop R).map h)
      (DCAG.HomComplex.TensorHomMap.mapDeg_v E E' J J' f g n α p q hpq)).trans ?_
    exact ((tildeOverTop R).map_comp _ _).trans
      (congrArg (fun w ↦ (tildeOverTop R).map (f.f p) ≫ w) ((tildeOverTop R).map_comp _ _))
  · refine Eq.trans (congrArg (fun w ↦ (tildeOverTop R).map (f.f p) ≫ w ≫
      (tildeOverTop R).map (g.f q))
        (affineHomComplexIso_inv_toOpen R E J a b hE hJ hfree n p q hpq α).symm) ?_
    exact (RingedSite.sectionsIso_homMap_v (specSite R) ((tildeHC R).map f)
      ((tildeHC R).map g) (⊤ : Opens (PrimeSpectrum.Top R)) n p q hpq _).symm

/-! ### Commutative squares -/

/-- A commuting square with the inverses of two isomorphisms gives one with the isomorphisms. -/
private lemma iso_hom_naturality {C : Type*} [Category C] {A B A' B' : C}
    (e : A ≅ B) (e' : A' ≅ B') (f : A ⟶ A') (g : B ⟶ B')
    (h : g ≫ e'.inv = e.inv ≫ f) : f ≫ e'.hom = e.hom ≫ g :=
  (CommSq.vert_inv (g := e.symm) (h := e'.symm) ⟨h⟩).w

/-- Four commuting squares compose to a commuting square. -/
private lemma paste_four_squares {C : Type*} [Category C]
    {S₀ S₁ S₂ S₃ S₄ T₀ T₁ T₂ T₃ T₄ : C}
    {u : S₀ ⟶ T₀} {a : S₀ ⟶ S₁} {a' : T₀ ⟶ T₁} {u₁ : S₁ ⟶ T₁}
    {b : S₁ ⟶ S₂} {b' : T₁ ⟶ T₂} {u₂ : S₂ ⟶ T₂}
    {c : S₂ ⟶ S₃} {c' : T₂ ⟶ T₃} {u₃ : S₃ ⟶ T₃}
    {d : S₃ ⟶ S₄} {d' : T₃ ⟶ T₄} {v : S₄ ⟶ T₄}
    (h₁ : u ≫ a' = a ≫ u₁) (h₂ : u₁ ≫ b' = b ≫ u₂) (h₃ : u₂ ≫ c' = c ≫ u₃)
    (h₄ : u₃ ≫ d' = d ≫ v) :
    u ≫ a' ≫ b' ≫ c' ≫ d' = (a ≫ b ≫ c ≫ d) ≫ v := by
  rw [reassoc_of% h₁, reassoc_of% h₂, reassoc_of% h₃, h₄]
  simp only [Category.assoc]

/-- Three commuting squares, the first over two factors, compose to a commuting square. -/
private lemma paste_double_then_two {C : Type*} [Category C]
    {S₀ S₁ S₂ S₃ S₄ T₀ T₁ T₂ T₃ T₄ : C}
    {u : S₀ ⟶ T₀} {a₁ : S₀ ⟶ S₁} {a₂ : S₁ ⟶ S₂}
    {b₁ : T₀ ⟶ T₁} {b₂ : T₁ ⟶ T₂} {u₂ : S₂ ⟶ T₂}
    {a₃ : S₂ ⟶ S₃} {b₃ : T₂ ⟶ T₃} {u₃ : S₃ ⟶ T₃}
    {a₄ : S₃ ⟶ S₄} {b₄ : T₃ ⟶ T₄} {u₄ : S₄ ⟶ T₄}
    (h₁ : u ≫ b₁ ≫ b₂ = (a₁ ≫ a₂) ≫ u₂)
    (h₂ : u₂ ≫ b₃ = a₃ ≫ u₃) (h₃ : u₃ ≫ b₄ = a₄ ≫ u₄) :
    u ≫ b₁ ≫ b₂ ≫ b₃ ≫ b₄ = (a₁ ≫ a₂ ≫ a₃ ≫ a₄) ≫ u₄ := by
  rw [reassoc_of% h₁, reassoc_of% h₂, h₃]
  simp only [Category.assoc]

/-! ### Chosen representatives -/

/-- The functor `K ↦ K̃` on derived categories. -/
private abbrev tildeD (R : CommRingCat.{u}) :
    DerivedCategory (ModuleCat.{u} R) ⥤ DerivedCategory (SpecHomModules R) :=
  (tildeH R).mapDerivedCategory

/-- A pseudo-coherent object is the class of a bounded above complex of finite free modules. -/
private lemma exists_pseudoCoherent_finiteFree_representative (R : CommRingCat.{u})
    (K : DerivedCategory (ModuleCat.{u} R))
    (hK : DCAG.PseudoCoherence.IsPseudoCoherent K) :
    ∃ (E : CochainComplex (ModuleCat.{u} R) ℤ) (b : ℤ),
      E.IsStrictlyLE b ∧
        (∀ i : ℤ, DCAG.PseudoCoherence.IsFiniteFree (E.X i)) ∧
        Nonempty ((DerivedCategory.Q).obj E ≅ K) := by
  obtain ⟨E, hE, e⟩ := hK
  obtain ⟨b, hb⟩ := hE.upperBound
  exact ⟨E, b, hb, hE.finiteFree, e⟩

/-- A bounded below object is the class of a bounded below K-injective complex. -/
private lemma exists_boundedBelow_kInjective_representative (R : CommRingCat.{u})
    (L : DerivedCategory (ModuleCat.{u} R))
    (hL : (DerivedCategory.TStructure.t).plus L) :
    ∃ (J : CochainComplex (ModuleCat.{u} R) ℤ) (a : ℤ),
      J.IsStrictlyGE a ∧ J.IsKInjective ∧ Nonempty (DerivedCategory.Q.obj J ≅ L) := by
  obtain ⟨a, ha⟩ := hL
  have : (DerivedCategory.TStructure.t).IsGE L a := ha
  obtain ⟨F, hF, ⟨eF⟩⟩ := L.exists_iso_Q_obj_of_isGE a
  have : F.IsStrictlyGE a := hF
  obtain ⟨r, -, hr⟩ := CochainComplex.exists_injectiveResolution_isStrictlyGE a F
  have : r.cocomplex.IsStrictlyGE a := hr
  exact ⟨r.cocomplex, a, hr,
    CochainComplex.isKInjective_of_injective r.cocomplex a,
    ⟨(asIso (DerivedCategory.Q.map r.ι)).symm ≪≫ eF.symm⟩⟩

/-- A bounded above complex of finite free modules with class `K`. -/
private structure PseudoRep (R : CommRingCat.{u}) (K : DerivedCategory (ModuleCat.{u} R)) where
  /-- The representing complex. -/
  cx : CochainComplex (ModuleCat.{u} R) ℤ
  /-- An upper bound for its support. -/
  bound : ℤ
  /-- The complex vanishes above `bound`. -/
  le : cx.IsStrictlyLE bound
  /-- Every term is finite free. -/
  free : ∀ i : ℤ, DCAG.PseudoCoherence.IsFiniteFree (cx.X i)
  /-- It represents the given derived object. -/
  iso : DerivedCategory.Q.obj cx ≅ K

/-- A bounded below K-injective complex with class `L`. -/
private structure PlusRep (R : CommRingCat.{u}) (L : DerivedCategory (ModuleCat.{u} R)) where
  /-- The representing complex. -/
  cx : CochainComplex (ModuleCat.{u} R) ℤ
  /-- A lower bound for its support. -/
  bound : ℤ
  /-- The complex vanishes below `bound`. -/
  ge : cx.IsStrictlyGE bound
  /-- The complex is K-injective. -/
  kinj : cx.IsKInjective
  /-- It represents the given derived object. -/
  iso : DerivedCategory.Q.obj cx ≅ L

/-- A pseudo-coherent object has a `PseudoRep`. -/
private lemma nonempty_pseudoRep (R : CommRingCat.{u}) (K : DerivedCategory (ModuleCat.{u} R))
    (hK : DCAG.PseudoCoherence.IsPseudoCoherent K) : Nonempty (PseudoRep R K) := by
  obtain ⟨E, b, hb, hfree, ⟨e⟩⟩ := exists_pseudoCoherent_finiteFree_representative R K hK
  exact ⟨⟨E, b, hb, hfree, e⟩⟩

/-- A bounded below object has a `PlusRep`. -/
private lemma nonempty_plusRep (R : CommRingCat.{u}) (L : DerivedCategory (ModuleCat.{u} R))
    (hL : (DerivedCategory.TStructure.t).plus L) : Nonempty (PlusRep R L) := by
  obtain ⟨J, a, ha, hkinj, ⟨e⟩⟩ := exists_boundedBelow_kInjective_representative R L hL
  exact ⟨⟨J, a, ha, hkinj, e⟩⟩

/-- A chosen bounded above complex of finite free modules with class `K`. -/
private noncomputable def pseudoRep (R : CommRingCat.{u})
    (K : DerivedCategory (ModuleCat.{u} R))
    (hK : DCAG.PseudoCoherence.IsPseudoCoherent K) : PseudoRep R K :=
  Classical.choice (nonempty_pseudoRep R K hK)

/-- A chosen bounded below K-injective complex with class `L`. -/
private noncomputable def plusRep (R : CommRingCat.{u}) (L : DerivedCategory (ModuleCat.{u} R))
    (hL : (DerivedCategory.TStructure.t).plus L) : PlusRep R L :=
  Classical.choice (nonempty_plusRep R L hL)

/-- If `M` is the class of `C`, then `M̃` is the class of `C̃`. -/
private noncomputable def repIso (R : CommRingCat.{u}) (M : DerivedCategory (ModuleCat.{u} R))
    (C : CochainComplex (ModuleCat.{u} R) ℤ) (e : DerivedCategory.Q.obj C ≅ M) :
    (tildeD R).obj M ≅ DerivedCategory.Q.obj ((tildeHC R).obj C) :=
  (tildeD R).mapIso e.symm ≪≫ (tildeH R).mapDerivedCategoryFactors.app C

/-! ### The comparison on a chosen pair of representatives -/

/-- For `E` and `J` as above, the class of the internal Hom complex of `Ẽ` and `J̃` is
`Rℋom(Ẽ, J̃)`. -/
private lemma isIso_affineStrictlyPerfectHomComparison (R : CommRingCat.{u})
    [HasDerivedCategory.{u + 1}
      (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf (specSite R).O))]
    (D : RingedSite.DerivedInternalHom.{u, u + 1} (specSite R))
    (E J : CochainComplex (ModuleCat.{u} R) ℤ) (a b : ℤ)
    (hE : E.IsStrictlyLE b) (hJ : J.IsStrictlyGE a)
    (hfree : ∀ i : ℤ, DCAG.PseudoCoherence.IsFiniteFree (E.X i)) :
    IsIso (RingedSite.strictlyPerfectHomComparison (specSite R) D
      ((tildeHC R).obj E) ((tildeHC R).obj J)) :=
  RingedSite.strictlyPerfectHomComparison_isIso_of_boundedAbove (specSite R)
    ((tildeHC R).obj E) ((tildeHC R).obj J) D a
    (tildeHC_isZero_of_isStrictlyGE R J a hJ)
    ⟨b, tildeHC_isZero_of_isStrictlyLE R E b hE⟩
    (fun i ↦ tildeObj_isFiniteFreeSummand R (E.X i) (hfree i))

/-- For `E` and `J` as above, the isomorphism of `Rℋom(Ẽ, J̃)` with the object associated with
`RHom(E, J)`. -/
private noncomputable def modelIso (R : CommRingCat.{u})
    (E J : CochainComplex (ModuleCat.{u} R) ℤ) (a b : ℤ)
    (hE : E.IsStrictlyLE b) (hJ : J.IsStrictlyGE a)
    (hfree : ∀ i : ℤ, DCAG.PseudoCoherence.IsFiniteFree (E.X i)) :
    ((DCAG.SheafOfModules.derivedSheafHom (Spec R).sheaf).obj
        (op (DerivedCategory.Q.obj ((tildeHC R).obj E)))).obj
          (DerivedCategory.Q.obj ((tildeHC R).obj J)) ≅
      (tildeD R).obj
        ((DCAG.DerivedHom.derivedHomAdjunction (R := R)).hom.obj
          (op (DerivedCategory.Q.obj E), DerivedCategory.Q.obj J)) :=
  haveI := hE
  haveI : ∀ i : ℤ, Projective (E.X i) := fun i ↦ projective_of_isFiniteFree (hfree i)
  haveI := isIso_affineStrictlyPerfectHomComparison R
    (DCAG.SheafOfModules.derivedInternalHom (Spec R).sheaf) E J a b hE hJ hfree
  (asIso (RingedSite.strictlyPerfectHomComparison (specSite R)
      (DCAG.SheafOfModules.derivedInternalHom (Spec R).sheaf)
      ((tildeHC R).obj E) ((tildeHC R).obj J))).symm ≪≫
    DerivedCategory.Q.mapIso (affineHomComplexIso R E J a b hE hJ hfree) ≪≫
    ((tildeH R).mapDerivedCategoryFactors.app (CochainComplex.HomComplexR R E J)).symm ≪≫
    (tildeD R).mapIso
      ((DCAG.DerivedHom.projectiveHomComparison (R := R)).iso E J b).symm

/-- The inverse of the comparison of the derived with the termwise internal Hom is natural. -/
private lemma strictlyPerfectHomComparison_inv_naturality (R : CommRingCat.{u})
    {A A' B B' : CochainComplex (SpecHomModules R) ℤ}
    [IsIso (RingedSite.strictlyPerfectHomComparison (specSite R)
      (DCAG.SheafOfModules.derivedInternalHom (Spec R).sheaf) A B)]
    [IsIso (RingedSite.strictlyPerfectHomComparison (specSite R)
      (DCAG.SheafOfModules.derivedInternalHom (Spec R).sheaf) A' B')] (k : A' ⟶ A) (h : B ⟶ B') :
    (((DCAG.SheafOfModules.derivedInternalHom (Spec R).sheaf).hom.map
        (DerivedCategory.Q.map k).op).app (DerivedCategory.Q.obj B) ≫
      ((DCAG.SheafOfModules.derivedInternalHom (Spec R).sheaf).hom.obj
        (op (DerivedCategory.Q.obj A'))).map (DerivedCategory.Q.map h)) ≫
        (asIso (RingedSite.strictlyPerfectHomComparison (specSite R)
          (DCAG.SheafOfModules.derivedInternalHom (Spec R).sheaf) A' B')).inv =
      (asIso (RingedSite.strictlyPerfectHomComparison (specSite R)
        (DCAG.SheafOfModules.derivedInternalHom (Spec R).sheaf) A B)).inv ≫
        DerivedCategory.Q.map (RingedSite.homMap (specSite R) k h) :=
  (CommSq.vert_inv
    (g := asIso (RingedSite.strictlyPerfectHomComparison (specSite R)
      (DCAG.SheafOfModules.derivedInternalHom (Spec R).sheaf) A B))
    (h := asIso (RingedSite.strictlyPerfectHomComparison (specSite R)
      (DCAG.SheafOfModules.derivedInternalHom (Spec R).sheaf) A' B'))
    ⟨RingedSite.strictlyPerfectHomComparison_naturality (specSite R)
      (DCAG.SheafOfModules.derivedInternalHom (Spec R).sheaf) A A' B B' k h⟩).w

/-- The isomorphism `modelIso` is natural for morphisms of complexes. -/
private lemma modelIso_naturality (R : CommRingCat.{u})
    (E E' J J' : CochainComplex (ModuleCat.{u} R) ℤ) (a b a' b' : ℤ)
    (hE : E.IsStrictlyLE b) (hJ : J.IsStrictlyGE a)
    (hfree : ∀ i : ℤ, DCAG.PseudoCoherence.IsFiniteFree (E.X i))
    (hE' : E'.IsStrictlyLE b') (hJ' : J'.IsStrictlyGE a')
    (hfree' : ∀ i : ℤ, DCAG.PseudoCoherence.IsFiniteFree (E'.X i))
    (k : E' ⟶ E) (h : J ⟶ J') :
    (((DCAG.SheafOfModules.derivedSheafHom (Spec R).sheaf).map
          (DerivedCategory.Q.map ((tildeHC R).map k)).op).app
          (DerivedCategory.Q.obj ((tildeHC R).obj J)) ≫
        ((DCAG.SheafOfModules.derivedSheafHom (Spec R).sheaf).obj
          (op (DerivedCategory.Q.obj ((tildeHC R).obj E')))).map
            (DerivedCategory.Q.map ((tildeHC R).map h))) ≫
      (modelIso R E' J' a' b' hE' hJ' hfree').hom =
    (modelIso R E J a b hE hJ hfree).hom ≫
      (tildeD R).map
        ((DCAG.DerivedHom.derivedHomAdjunction (R := R)).hom.map
          (show (op (DerivedCategory.Q.obj E), DerivedCategory.Q.obj J) ⟶
            (op (DerivedCategory.Q.obj E'), DerivedCategory.Q.obj J') from
            ((DerivedCategory.Q.map k).op, DerivedCategory.Q.map h))) := by
  have := hE
  have := hE'
  have : ∀ i : ℤ, Projective (E.X i) := fun i ↦ projective_of_isFiniteFree (hfree i)
  have : ∀ i : ℤ, Projective (E'.X i) := fun i ↦ projective_of_isFiniteFree (hfree' i)
  have := isIso_affineStrictlyPerfectHomComparison R
    (DCAG.SheafOfModules.derivedInternalHom (Spec R).sheaf) E J a b hE hJ hfree
  have := isIso_affineStrictlyPerfectHomComparison R
    (DCAG.SheafOfModules.derivedInternalHom (Spec R).sheaf) E' J' a' b' hE' hJ' hfree'
  have h₁ := strictlyPerfectHomComparison_inv_naturality R ((tildeHC R).map k) ((tildeHC R).map h)
  have h₂ := map_comp_naturality DerivedCategory.Q
    (iso_hom_naturality (affineHomComplexIso R E J a b hE hJ hfree)
      (affineHomComplexIso R E' J' a' b' hE' hJ' hfree') _ _
      (affineHomComplexIso_inv_naturality R E E' J J' a b a' b' hE hJ hfree hE' hJ' hfree' k h))
  have h₃ := (CommSq.vert_inv
    (g := (tildeH R).mapDerivedCategoryFactors.app (CochainComplex.HomComplexR R E J))
    (h := (tildeH R).mapDerivedCategoryFactors.app (CochainComplex.HomComplexR R E' J'))
    ⟨(tildeH R).mapDerivedCategoryFactors_hom_naturality
      (DCAG.HomComplex.TensorHomMap.map E E' J J' k h)⟩).w
  have h₄ := map_comp_naturality (tildeD R)
    (CommSq.vert_inv
      (g := (DCAG.DerivedHom.projectiveHomComparison (R := R)).iso E J b)
      (h := (DCAG.DerivedHom.projectiveHomComparison (R := R)).iso E' J' b')
      ⟨(DCAG.DerivedHom.projectiveHomComparison (R := R)).naturality
        E E' J J' b b' k h⟩).w
  exact paste_four_squares h₁ h₂ h₃ h₄

/-! ### Lifting a derived morphism to the chosen representatives -/

/-- The chosen complex with class `K` is K-projective. -/
private lemma isKProjective_pseudoRep (R : CommRingCat.{u})
    (K : DerivedCategory (ModuleCat.{u} R))
    (hK : DCAG.PseudoCoherence.IsPseudoCoherent K) :
    (pseudoRep R K hK).cx.IsKProjective := by
  have := (pseudoRep R K hK).le
  have : ∀ i : ℤ, Projective ((pseudoRep R K hK).cx.X i) := fun i ↦
    projective_of_isFiniteFree ((pseudoRep R K hK).free i)
  exact CochainComplex.isKProjective_of_projective _ (pseudoRep R K hK).bound

/-- The isomorphism of an object with the class of a chosen complex is natural. -/
private lemma rep_naturality {C D E : Type*} [Category C] [Category D] [Category E]
    (Qc : C ⥤ D) (G : D ⥤ E) (P : C ⥤ E) (c : Qc ⋙ G ≅ P)
    {X X' : C} {M M' : D} (eM : Qc.obj X ≅ M) (eM' : Qc.obj X' ≅ M')
    (w : M ⟶ M') (k : X ⟶ X') (hk : Qc.map k = eM.hom ≫ w ≫ eM'.inv) :
    G.map w ≫ G.map eM'.inv ≫ (c.app X').hom =
      (G.map eM.inv ≫ (c.app X).hom) ≫ P.map k := by
  have hc : G.map (Qc.map k) ≫ (c.app X').hom = (c.app X).hom ≫ P.map k :=
    c.hom.naturality k
  rw [Category.assoc, ← hc, ← Category.assoc (G.map eM.inv),
    ← CategoryTheory.Functor.map_comp, hk, Iso.inv_hom_id_assoc,
    CategoryTheory.Functor.map_comp, Category.assoc]

/-- The functor `Rℋom` of two variables on `Spec R`. -/
private noncomputable abbrev sheafDerivedHomPair (R : CommRingCat.{u})
    [HasSheafify (Opens.grothendieckTopology (Spec R)) AddCommGrpCat.{u}]
    [(Opens.grothendieckTopology (Spec R)).WEqualsLocallyBijective AddCommGrpCat.{u}] :
    (DerivedCategory (SpecHomModules R))ᵒᵖ × DerivedCategory (SpecHomModules R) ⥤
      DerivedCategory (SpecHomModules R) :=
  CategoryTheory.Functor.uncurry.obj (DCAG.SheafOfModules.derivedSheafHom (Spec R).sheaf)

/-! ### The comparison on an affine scheme -/

/-- For `K` pseudo-coherent and `L` bounded below in `D(R)`, the isomorphism of `Rℋom(K̃, L̃)` with
the object associated with `RHom_R(K, L)`. -/
@[no_expose, stacks 0A6H "part (3)(a)"]
noncomputable def affinePseudoCoherentDerivedSheafHomIso (R : CommRingCat.{u})
    (K L : DerivedCategory (ModuleCat.{u} R))
    (hK : DCAG.PseudoCoherence.IsPseudoCoherent K)
    (hL : (DerivedCategory.TStructure.t).plus L) :
    ((DCAG.SheafOfModules.derivedSheafHom (Spec R).sheaf).obj
        (op ((tilde.functor R).mapDerivedCategory.obj K))).obj
          ((tilde.functor R).mapDerivedCategory.obj L) ≅
      (tilde.functor R).mapDerivedCategory.obj
        ((DCAG.DerivedHom.derivedHomAdjunction (R := R)).hom.obj (op K, L)) :=
  ((DCAG.SheafOfModules.derivedSheafHom (Spec R).sheaf).mapIso
      (repIso R K (pseudoRep R K hK).cx (pseudoRep R K hK).iso).op.symm).app
        ((tildeD R).obj L) ≪≫
    ((DCAG.SheafOfModules.derivedSheafHom (Spec R).sheaf).obj
      (op (DerivedCategory.Q.obj ((tildeHC R).obj (pseudoRep R K hK).cx)))).mapIso
        (repIso R L (plusRep R L hL).cx (plusRep R L hL).iso) ≪≫
    modelIso R (pseudoRep R K hK).cx (plusRep R L hL).cx (plusRep R L hL).bound
      (pseudoRep R K hK).bound (pseudoRep R K hK).le (plusRep R L hL).ge
      (pseudoRep R K hK).free ≪≫
    (tildeD R).mapIso
      ((DCAG.DerivedHom.derivedHomAdjunction (R := R)).hom.mapIso
        (Iso.prod (pseudoRep R K hK).iso.op.symm (plusRep R L hL).iso))

/-- The isomorphisms of `K̃` and `L̃` with the complexes associated with the chosen representatives
are natural for lifts `k` and `w` of `f` and `g`. -/
private lemma repIso_pair_naturality (R : CommRingCat.{u})
    {K K' L L' : DerivedCategory (ModuleCat.{u} R)}
    (hK : DCAG.PseudoCoherence.IsPseudoCoherent K)
    (hK' : DCAG.PseudoCoherence.IsPseudoCoherent K')
    (hL : (DerivedCategory.TStructure.t).plus L)
    (hL' : (DerivedCategory.TStructure.t).plus L')
    (f : K' ⟶ K) (g : L ⟶ L') (k : (pseudoRep R K' hK').cx ⟶ (pseudoRep R K hK).cx)
    (hk : DerivedCategory.Q.map k =
      (pseudoRep R K' hK').iso.hom ≫ f ≫ (pseudoRep R K hK).iso.inv)
    (w : (plusRep R L hL).cx ⟶ (plusRep R L' hL').cx)
    (hw : DerivedCategory.Q.map w =
      (plusRep R L hL).iso.hom ≫ g ≫ (plusRep R L' hL').iso.inv) :
    (show ((op ((tildeD R).obj K), (tildeD R).obj L) :
          (DerivedCategory (SpecHomModules R))ᵒᵖ × DerivedCategory (SpecHomModules R)) ⟶
        (op ((tildeD R).obj K'), (tildeD R).obj L') from
        (((tildeD R).map f).op, (tildeD R).map g)) ≫
      (show ((op ((tildeD R).obj K'), (tildeD R).obj L') :
          (DerivedCategory (SpecHomModules R))ᵒᵖ × DerivedCategory (SpecHomModules R)) ⟶
        (op (DerivedCategory.Q.obj ((tildeHC R).obj (pseudoRep R K' hK').cx)),
          DerivedCategory.Q.obj ((tildeHC R).obj (plusRep R L' hL').cx)) from
        ((repIso R K' (pseudoRep R K' hK').cx (pseudoRep R K' hK').iso).inv.op,
          (repIso R L' (plusRep R L' hL').cx (plusRep R L' hL').iso).hom)) =
    (show ((op ((tildeD R).obj K), (tildeD R).obj L) :
          (DerivedCategory (SpecHomModules R))ᵒᵖ × DerivedCategory (SpecHomModules R)) ⟶
        (op (DerivedCategory.Q.obj ((tildeHC R).obj (pseudoRep R K hK).cx)),
          DerivedCategory.Q.obj ((tildeHC R).obj (plusRep R L hL).cx)) from
        ((repIso R K (pseudoRep R K hK).cx (pseudoRep R K hK).iso).inv.op,
          (repIso R L (plusRep R L hL).cx (plusRep R L hL).iso).hom)) ≫
      ((DerivedCategory.Q.map ((tildeHC R).map k)).op,
        DerivedCategory.Q.map ((tildeHC R).map w)) := by
  have hcon : (repIso R K' (pseudoRep R K' hK').cx (pseudoRep R K' hK').iso).inv ≫
        (tildeD R).map f =
      DerivedCategory.Q.map ((tildeHC R).map k) ≫
        (repIso R K (pseudoRep R K hK).cx (pseudoRep R K hK).iso).inv :=
    (CommSq.vert_inv
      (g := repIso R K' (pseudoRep R K' hK').cx (pseudoRep R K' hK').iso)
      (h := repIso R K (pseudoRep R K hK).cx (pseudoRep R K hK).iso)
      ⟨rep_naturality DerivedCategory.Q (tildeD R) _
        (tildeH R).mapDerivedCategoryFactors
        (pseudoRep R K' hK').iso (pseudoRep R K hK).iso f k hk⟩).w.symm
  have hcov : (tildeD R).map g ≫
        (repIso R L' (plusRep R L' hL').cx (plusRep R L' hL').iso).hom =
      (repIso R L (plusRep R L hL).cx (plusRep R L hL).iso).hom ≫
        DerivedCategory.Q.map ((tildeHC R).map w) :=
    rep_naturality DerivedCategory.Q (tildeD R) _
      (tildeH R).mapDerivedCategoryFactors
      (plusRep R L hL).iso (plusRep R L' hL').iso g w hw
  exact Prod.ext (congrArg Quiver.Hom.op hcon) hcov

/-- The isomorphisms of `K` and `L` with the classes of the chosen representatives are natural for
lifts `k` and `w` of `f` and `g`. -/
private lemma rep_pair_naturality (R : CommRingCat.{u})
    {K K' L L' : DerivedCategory (ModuleCat.{u} R)}
    (hK : DCAG.PseudoCoherence.IsPseudoCoherent K)
    (hK' : DCAG.PseudoCoherence.IsPseudoCoherent K')
    (hL : (DerivedCategory.TStructure.t).plus L)
    (hL' : (DerivedCategory.TStructure.t).plus L')
    (f : K' ⟶ K) (g : L ⟶ L') (k : (pseudoRep R K' hK').cx ⟶ (pseudoRep R K hK).cx)
    (hk : DerivedCategory.Q.map k =
      (pseudoRep R K' hK').iso.hom ≫ f ≫ (pseudoRep R K hK).iso.inv)
    (w : (plusRep R L hL).cx ⟶ (plusRep R L' hL').cx)
    (hw : DerivedCategory.Q.map w =
      (plusRep R L hL).iso.hom ≫ g ≫ (plusRep R L' hL').iso.inv) :
    (show ((op (DerivedCategory.Q.obj (pseudoRep R K hK).cx),
            DerivedCategory.Q.obj (plusRep R L hL).cx) :
          (DerivedCategory (ModuleCat.{u} R))ᵒᵖ × DerivedCategory (ModuleCat.{u} R)) ⟶
        (op (DerivedCategory.Q.obj (pseudoRep R K' hK').cx),
          DerivedCategory.Q.obj (plusRep R L' hL').cx) from
        ((DerivedCategory.Q.map k).op, DerivedCategory.Q.map w)) ≫
      ((pseudoRep R K' hK').iso.inv.op, (plusRep R L' hL').iso.hom) =
    (show ((op (DerivedCategory.Q.obj (pseudoRep R K hK).cx),
            DerivedCategory.Q.obj (plusRep R L hL).cx) :
          (DerivedCategory (ModuleCat.{u} R))ᵒᵖ × DerivedCategory (ModuleCat.{u} R)) ⟶
        (op K, L) from
        ((pseudoRep R K hK).iso.inv.op, (plusRep R L hL).iso.hom)) ≫
      (show ((op K, L) :
          (DerivedCategory (ModuleCat.{u} R))ᵒᵖ × DerivedCategory (ModuleCat.{u} R)) ⟶
        (op K', L') from (f.op, g)) := by
  have h1 : (pseudoRep R K' hK').iso.inv ≫ DerivedCategory.Q.map k =
      f ≫ (pseudoRep R K hK).iso.inv :=
    (congrArg (fun z ↦ (pseudoRep R K' hK').iso.inv ≫ z) hk).trans
      (Iso.inv_hom_id_assoc _ _)
  have h2 : DerivedCategory.Q.map w ≫ (plusRep R L' hL').iso.hom =
      (plusRep R L hL).iso.hom ≫ g := by
    rw [hw]
    simp
  exact Prod.ext (congrArg Quiver.Hom.op h1) h2

/-- The isomorphism `affinePseudoCoherentDerivedSheafHomIso` is natural in both variables. -/
private lemma affinePseudoCoherentDerivedSheafHomIso_naturality (R : CommRingCat.{u})
    {K K' L L' : DerivedCategory (ModuleCat.{u} R)}
    (hK : DCAG.PseudoCoherence.IsPseudoCoherent K)
    (hK' : DCAG.PseudoCoherence.IsPseudoCoherent K')
    (hL : (DerivedCategory.TStructure.t).plus L)
    (hL' : (DerivedCategory.TStructure.t).plus L')
    (f : K' ⟶ K) (g : L ⟶ L') :
    (((DCAG.SheafOfModules.derivedSheafHom (Spec R).sheaf).map
          ((tildeD R).map f).op).app ((tildeD R).obj L) ≫
        ((DCAG.SheafOfModules.derivedSheafHom (Spec R).sheaf).obj
          (op ((tildeD R).obj K'))).map ((tildeD R).map g)) ≫
      (affinePseudoCoherentDerivedSheafHomIso R K' L' hK' hL').hom =
    (affinePseudoCoherentDerivedSheafHomIso R K L hK hL).hom ≫
      (tildeD R).map
        ((DCAG.DerivedHom.derivedHomAdjunction (R := R)).hom.map
          (show (op K, L) ⟶ (op K', L') from (f.op, g))) := by
  have := isKProjective_pseudoRep R K' hK'
  have := (plusRep R L' hL').kinj
  obtain ⟨k, hk⟩ := CochainComplex.IsKProjective.Q_map_surjective
    (pseudoRep R K' hK').cx (pseudoRep R K hK).cx
    ((pseudoRep R K' hK').iso.hom ≫ f ≫ (pseudoRep R K hK).iso.inv)
  obtain ⟨w, hw⟩ := DerivedCategory.Q_map_surjective_of_isKInjective
    (plusRep R L hL).cx (plusRep R L' hL').cx
    ((plusRep R L hL).iso.hom ≫ g ≫ (plusRep R L' hL').iso.inv)
  have hpair := repIso_pair_naturality R hK hK' hL hL' f g k hk w hw
  have hpair2 := rep_pair_naturality R hK hK' hL hL' f g k hk w hw
  exact paste_double_then_two
    (map_comp_naturality (sheafDerivedHomPair R) hpair)
    (modelIso_naturality R (pseudoRep R K hK).cx (pseudoRep R K' hK').cx
      (plusRep R L hL).cx (plusRep R L' hL').cx
      (plusRep R L hL).bound (pseudoRep R K hK).bound
      (plusRep R L' hL').bound (pseudoRep R K' hK').bound
      (pseudoRep R K hK).le (plusRep R L hL).ge (pseudoRep R K hK).free
      (pseudoRep R K' hK').le (plusRep R L' hL').ge (pseudoRep R K' hK').free k w)
    (map_comp_naturality (tildeD R)
      (map_comp_naturality
        (DCAG.DerivedHom.derivedHomAdjunction (R := R)).hom hpair2))

/-- The isomorphism `affinePseudoCoherentDerivedSheafHomIso` is natural in `K`. -/
@[stacks 0A6H "part (3)(a), naturality"]
theorem affinePseudoCoherentDerivedSheafHomIso_natural_left (R : CommRingCat.{u})
    {K K' L : DerivedCategory (ModuleCat.{u} R)}
    (hK : DCAG.PseudoCoherence.IsPseudoCoherent K)
    (hK' : DCAG.PseudoCoherence.IsPseudoCoherent K')
    (hL : (DerivedCategory.TStructure.t).plus L) (f : K' ⟶ K) :
    ((DCAG.SheafOfModules.derivedSheafHom (Spec R).sheaf).map
        ((tilde.functor R).mapDerivedCategory.map f).op).app
          ((tilde.functor R).mapDerivedCategory.obj L) ≫
      (affinePseudoCoherentDerivedSheafHomIso R K' L hK' hL).hom =
    (affinePseudoCoherentDerivedSheafHomIso R K L hK hL).hom ≫
      (tilde.functor R).mapDerivedCategory.map
        ((DCAG.DerivedHom.derivedHomAdjunction (R := R)).hom.map
          (f.op, 𝟙 L)) :=
  comp_eq_of_snd_eq_id
    ((congrArg (fun z ↦ ((DCAG.SheafOfModules.derivedSheafHom (Spec R).sheaf).obj
          (op ((tildeD R).obj K'))).map z)
        (CategoryTheory.Functor.map_id (tildeD R) L)).trans
      (CategoryTheory.Functor.map_id
        ((DCAG.SheafOfModules.derivedSheafHom (Spec R).sheaf).obj
          (op ((tildeD R).obj K'))) ((tildeD R).obj L)))
    (affinePseudoCoherentDerivedSheafHomIso_naturality R hK hK' hL hL f (𝟙 L))

end AlgebraicGeometry

end

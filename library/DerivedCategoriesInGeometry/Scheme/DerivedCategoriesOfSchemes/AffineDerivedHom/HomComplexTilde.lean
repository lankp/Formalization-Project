/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/DerivedTilde/AffineDerivedHom/HomComplexTilde.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.MoreOnAlgebra.Perfect.Defs
public import Preliminaries.MoreOnAlgebra.KFlat.QuasiIso
public import Preliminaries.MoreOnAlgebra.KFlat.Basic
public import Preliminaries.MoreOnAlgebra.HomComplex.ProjectiveRHom
public import Preliminaries.DerivedCategories.DistinguishedOfIso
public import Preliminaries.CohomologyOnSites.StrictlyPerfect.StrictlyPerfectHomFiniteFree
public import Preliminaries.CohomologyOnSites.StrictlyPerfect.HomComplexComparison
public import Preliminaries.CohomologyOfSheaves.InternalHom.DerivedInternalHom
public import Preliminaries.Categories.IsoNaturality
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Preliminaries.CohomologyOfSheaves.HomComplexAndStrictPerfection.InternalHomComplex
public import Preliminaries.CohomologyOnSites.InternalHom.HomComplexFunctoriality
public import Preliminaries.CohomologyOnSites.Localization.RestrictionOfModules
public import Preliminaries.CohomologyOnSites.StrictlyPerfect.HomComplexOfAStrictlyPerfectComplex
public import Preliminaries.HomologicalAlgebra.Homology.QuasiIso
public import Preliminaries.MoreOnAlgebra.HomComplex.Basic
public import Preliminaries.SitesAndSheaves.MorphismOfSites.MorphismDefs
public import SchemeTheory.Schemes.ModuleSpecGammaAdditive
public import SchemeTheory.Schemes.Modules.AffineInternalHom
public import SchemeTheory.Schemes.PseudoCoherentRelative.TildeExact

/-!
# The internal Hom complex of complexes of quasi-coherent modules on an affine scheme

Let `P` be a bounded complex of finite projective `R`-modules and `L` a complex of `R`-modules. On
`Spec R` the internal Hom complex of `P̃` and `L̃` is the complex attached to `Hom_R(P, L)`. In each
degree this is [Stacks, Tag 01I8]; the derived statement is [Stacks, Tag 0A6H], part (3)(b).

## Main definitions

* `AlgebraicGeometry.affineInternalHomTildeIso`: `ℋom(M̃, Ñ)` is the sheaf attached to
  `Hom_R(M, N)`, for a finitely presented module `M`.
* `AlgebraicGeometry.affineHomSectionsComplexIso`: the global sections of the internal Hom complex
  of `P̃` and `L̃` form the complex `Hom_R(P, L)`.
* `AlgebraicGeometry.affineHomComplexTildeIso`: the internal Hom complex of `P̃` and `L̃` is the
  complex attached to `Hom_R(P, L)`.

## Main results

* `AlgebraicGeometry.affineHomComplexTildeIso_inv_toOpen`: the inverse of this isomorphism takes a
  cochain `α` to the cochain of sheaf maps attached to `α`.

## Implementation notes

The statements use the ringed site `specSite R`, whose modules are the `𝒪_{Spec R}`-modules by
definition. The isomorphism is built from the global sections, since a termwise one need not commute
with the differentials.

## References

* [Stacks Project, Tag 01I8](https://stacks.math.columbia.edu/tag/01I8)
* [Stacks Project, Tag 0A6H](https://stacks.math.columbia.edu/tag/0A6H)
* [Stacks Project, Tag 08JH](https://stacks.math.columbia.edu/tag/08JH)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open AlgebraicGeometry.RingedSite DCAG.SheafOfModules

universe u

namespace AlgebraicGeometry

attribute [local instance] HasDerivedCategory.standard
  AlgebraicGeometry.tilde.preservesFiniteLimits
  DCAG.AffineTilde.preservesFiniteColimits_tildeFunctor

/-! ### The ringed site of `Spec R` -/

/-- The ringed site of opens of `Spec R`. It is reducible, since its modules are the
`𝒪_{Spec R}`-modules by definition. -/
abbrev specSite (R : CommRingCat.{u}) : RingedSite.{u, u, u} :=
  DCAG.SheafOfModules.ringedSite (Spec R).sheaf

/-- The complex of `𝒪_{Spec R}`-modules attached to a complex of `R`-modules. It is reducible, for
the instances of `tilde.functor R`. -/
abbrev tildeCx (R : CommRingCat.{u}) :
    CochainComplex (ModuleCat.{u} R) ℤ ⥤
      CochainComplex ((Spec R).Modules) ℤ :=
  (tilde.functor R).mapHomologicalComplex (ComplexShape.up ℤ)

/-- The functor `M ↦ M̃` followed by the restriction to the largest open. It is reducible, for the
instances of a composite. -/
abbrev tildeTop (R : CommRingCat.{u}) :=
  tilde.functor R ⋙ SheafOfModules.overFunctor
    (structureSheaf (Spec.structureSheaf R)) (⊤ : Opens (PrimeSpectrum.Top R))

/-- The functor `tildeTop R` is additive. -/
instance tildeTop_additive (R : CommRingCat.{u}) : (tildeTop R).Additive :=
  ⟨by intros; exact tildeOverTop_map_add R _ _⟩

/-! ### The terms of the internal Hom complex -/

/-- The internal Hom sheaf of `M̃` and `Ñ` with its description of sections: over `U` they are the
morphisms of the restrictions to `U`. -/
def affineInternalHomSheafPackage (R : CommRingCat.{u}) (M N : ModuleCat.{u} R) :
    SheafHom (Spec.structureSheaf R) (tilde M) (tilde N) where
  obj := internalHomSheaf (specSite R) ((tilde.functor R).obj M) ((tilde.functor R).obj N)
  sectionsEquiv U :=
    { toFun := fun s ↦ ⟨s⟩
      invFun := fun f ↦ f.val
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl }
  restrict_natural := by intros; rfl
  smul_natural := by intros; rfl

/-- For a finitely presented module `M` the internal Hom sheaf of `M̃` and `Ñ` is the sheaf attached
to `Hom_R(M, N)` [Stacks, Tag 01I8]. -/
def affineInternalHomTildeIso (R : CommRingCat.{u}) (M N : ModuleCat.{u} R)
    [Module.FinitePresentation R M] :
    internalHomSheaf (specSite R) ((tilde.functor R).obj M) ((tilde.functor R).obj N) ≅
      (tilde.functor R).obj (ModuleCat.of R (M ⟶ N)) :=
  (internalHomTildeIso R M N (affineInternalHomSheafPackage R M N)).iso

/-- A Hom cochain of degree `n` is a family of linear maps `P^{-q} ⟶ L^{n - q}`. -/
def cochainFamilyLinearEquiv {R : Type u} [CommRing R]
    (P L : CochainComplex (ModuleCat.{u} R) ℤ) (n : ℤ) :
    CochainComplex.HomComplex.Cochain P L n ≃ₗ[R]
      ((q : ℤ) → (P.X (-q) ⟶ L.X (n - q))) := by
  let e : ℤ ≃ CochainComplex.HomComplex.Triplet n :=
    { toFun := fun q ↦ ⟨-q, n - q, by lia⟩
      invFun := fun t ↦ -t.p
      left_inv := fun q ↦ neg_neg q
      right_inv := by
        rintro ⟨p, q, hpq⟩
        dsimp
        congr 1 <;> lia }
  exact (LinearEquiv.piCongrLeft R
    (fun t : CochainComplex.HomComplex.Triplet n ↦ P.X t.p ⟶ L.X t.q) e).symm

/-- The functor `M ↦ M̃` preserves coproducts indexed by `ℤ`. -/
private def affineTildeCoproductIso (R : CommRingCat.{u}) (A : ℤ → ModuleCat.{u} R) :
    (∐ fun q ↦ (tilde.functor R).obj (A q)) ≅ (tilde.functor R).obj (∐ A) :=
  (HasColimit.isoOfNatIso (Discrete.compNatIsoDiscrete A (tilde.functor R))).symm ≪≫
    (preservesColimitIso (tilde.functor R) (Discrete.functor A)).symm

/-- A term of `P̃` vanishes where the term of `P` does. -/
lemma tildeC_support_subset (R : CommRingCat.{u})
    (P : CochainComplex (ModuleCat.{u} R) ℤ) :
    {i : ℤ | ¬ IsZero (((tildeCx R).obj P).X i)} ⊆ {i : ℤ | ¬ IsZero (P.X i)} :=
  fun _ hi hzero ↦ hi ((tilde.functor R).map_isZero hzero)

/-- For a bounded complex `P` of finite projective modules the `n`-th term of the internal Hom
complex of `P̃` and `L̃` is the sheaf attached to the `n`-th term of `Hom_R(P, L)`. -/
private def affineHomDegreeTildeIso (R : CommRingCat.{u})
    (P L : CochainComplex (ModuleCat.{u} R) ℤ)
    [∀ i, Projective (P.X i)] [∀ i, Module.Finite R (P.X i)]
    (hP : {i : ℤ | ¬ IsZero (P.X i)}.Finite) (n : ℤ) :
    (sheafHomComplex (specSite R) ((tildeCx R).obj P) ((tildeCx R).obj L)).obj.X n ≅
      (tilde.functor R).obj ((CochainComplex.HomComplexR R P L).X n) := by
  classical
  let E := (tildeCx R).obj P
  let F := (tildeCx R).obj L
  let A : ℤ → ModuleCat.{u} R := fun q ↦ ModuleCat.of R (P.X (-q) ⟶ L.X (n - q))
  let s := hP.toFinset.image (fun i : ℤ ↦ -i)
  have hs : ∀ q, q ∉ s → IsZero (A q) := by
    intro q hq
    have hPzero : IsZero (P.X (-q)) := by
      by_contra hzero
      exact hq (Finset.mem_image.mpr ⟨-q, hP.mem_toFinset.mpr hzero, neg_neg q⟩)
    have : Subsingleton (P.X (-q) ⟶ L.X (n - q)) :=
      Subsingleton.intro fun f g ↦ hPzero.eq_of_src _ _
    exact ModuleCat.isZero_of_subsingleton _
  have hterms : ∀ q : ℤ,
      internalHomSheaf (specSite R) (E.X (-q)) (F.X (n - q)) ≅ (tilde.functor R).obj (A q) := by
    intro q
    have : Module.FinitePresentation R (P.X (-q)) :=
      Module.finitePresentation_of_projective R (P.X (-q))
    exact affineInternalHomTildeIso R (P.X (-q)) (L.X (n - q))
  let eA : ModuleCat.of R (∀ q : ℤ, P.X (-q) ⟶ L.X (n - q)) ≅ ∐ A :=
    (ModuleCat.piIsoPi A).symm ≪≫ productCoproductIsoOfFiniteSupport A s hs
  exact (strictlyPerfectHomDegreeIso (specSite R) E F
      (hP.subset (tildeC_support_subset R P)) n).trans
    ((Sigma.mapIso hterms).trans
      ((affineTildeCoproductIso R A) ≪≫
        (tilde.functor R).mapIso eA.symm ≪≫
        (tilde.functor R).mapIso (cochainFamilyLinearEquiv P L n).toModuleIso.symm))

/-! ### Global sections -/

/-- A fully faithful additive functor is bijective on Hom cochains. -/
def fullyFaithfulCochainAddEquiv {C D : Type*} [Category C] [Category D]
    [Preadditive C] [Preadditive D] (T : C ⥤ D) [T.Additive] (hT : T.FullyFaithful)
    (P L : CochainComplex C ℤ) (n : ℤ) :
    CochainComplex.HomComplex.Cochain P L n ≃+
      CochainComplex.HomComplex.Cochain
        ((T.mapHomologicalComplex (ComplexShape.up ℤ)).obj P)
        ((T.mapHomologicalComplex (ComplexShape.up ℤ)).obj L) n where
  toFun z := z.map T
  invFun z := CochainComplex.HomComplex.Cochain.mk fun p q h ↦ hT.preimage (z.v p q h)
  left_inv z := by
    ext p q h
    exact hT.preimage_map _
  right_inv z := by
    ext p q h
    exact hT.map_preimage _
  map_add' z w := CochainComplex.HomComplex.Cochain.map_add z w T

/-- The Hom cochain of modules attached to a global section of the internal Hom complex of `P̃` and
`L̃`. -/
def affineHomSectionsLinearMap (R : CommRingCat.{u})
    (P L : CochainComplex (ModuleCat.{u} R) ℤ) (n : ℤ) :
    (moduleSpecΓFunctor (R := R)).obj
      ((sheafHomComplex (specSite R) ((tildeCx R).obj P) ((tildeCx R).obj L)).obj.X n) →ₗ[R]
      CochainComplex.HomComplex.Cochain P L n :=
  (cochainFamilyLinearEquiv P L n).symm.toLinearMap.comp
    (LinearMap.pi fun q ↦
      (sheafHomTildeΓLinearEquiv R (P.X (-q)) (L.X (n - q))
        (affineInternalHomSheafPackage R (P.X (-q)) (L.X (n - q)))).toLinearMap.comp
          ((moduleSpecΓFunctor (R := R)).map (homDegreeProjection (specSite R)
            ((tildeCx R).obj P) ((tildeCx R).obj L) n q)).hom)

/-- The components of `affineHomSectionsLinearMap` at a section `s` are the preimages under
`tildeTop` of the components of `s`. -/
lemma affineHomSectionsLinearMap_v (R : CommRingCat.{u})
    (P L : CochainComplex (ModuleCat.{u} R) ℤ) (n p q : ℤ) (hpq : p + n = q)
    (s : (moduleSpecΓFunctor (R := R)).obj
      ((sheafHomComplex (specSite R) ((tildeCx R).obj P) ((tildeCx R).obj L)).obj.X n)) :
    (affineHomSectionsLinearMap R P L n s).v p q hpq =
      (fullyFaithfulTildeOverTop R).preimage
        (((sheafHomComplex (specSite R) ((tildeCx R).obj P) ((tildeCx R).obj L)).sectionsEquiv
          ⊤ n s).v p q hpq) := by
  have hv (t : ℤ) : (affineHomSectionsLinearMap R P L n s).v (-t) (n - t) (by lia) =
      (fullyFaithfulTildeOverTop R).preimage
        (((sheafHomComplex (specSite R) ((tildeCx R).obj P)
          ((tildeCx R).obj L)).sectionsEquiv ⊤ n s).v (-t) (n - t) (by lia)) :=
    congrFun ((cochainFamilyLinearEquiv P L n).apply_symm_apply _) t
  obtain ⟨t, rfl⟩ : ∃ t : ℤ, p = -t := ⟨-p, by lia⟩
  obtain rfl : q = n - t := by lia
  exact hv t

/-- The functor `tildeTop` takes the Hom cochain attached to a section `s` to the Hom cochain of
`s`. -/
lemma affineHomSectionsLinearMap_map (R : CommRingCat.{u})
    (P L : CochainComplex (ModuleCat.{u} R) ℤ) (n : ℤ)
    (s : (moduleSpecΓFunctor (R := R)).obj
      ((sheafHomComplex (specSite R) ((tildeCx R).obj P) ((tildeCx R).obj L)).obj.X n)) :
    (affineHomSectionsLinearMap R P L n s).map (tildeTop R) =
      (sheafHomComplex (specSite R) ((tildeCx R).obj P)
        ((tildeCx R).obj L)).sectionsEquiv ⊤ n s := by
  ext p q hpq : 1
  rw [CochainComplex.HomComplex.Cochain.map_v, affineHomSectionsLinearMap_v]
  exact (fullyFaithfulTildeOverTop R).map_preimage _

/-- The global sections of the `n`-th term of the internal Hom complex of `P̃` and `L̃` are the Hom
cochains of `P` and `L` of degree `n`. -/
def affineHomSectionsLinearEquiv (R : CommRingCat.{u})
    (P L : CochainComplex (ModuleCat.{u} R) ℤ) (n : ℤ) :
    (moduleSpecΓFunctor (R := R)).obj
      ((sheafHomComplex (specSite R) ((tildeCx R).obj P) ((tildeCx R).obj L)).obj.X n) ≃ₗ[R]
      CochainComplex.HomComplex.Cochain P L n := by
  let e := (sheafHomComplex (specSite R) ((tildeCx R).obj P)
    ((tildeCx R).obj L)).sectionsEquiv ⊤ n
  let e' := fullyFaithfulCochainAddEquiv (tildeTop R) (fullyFaithfulTildeOverTop R) P L n
  apply LinearEquiv.ofBijective (affineHomSectionsLinearMap R P L n)
  have he : (affineHomSectionsLinearMap R P L n : _ → _) = fun s ↦ e'.symm (e s) := by
    funext s
    apply e'.injective
    exact (affineHomSectionsLinearMap_map R P L n s).trans (e'.apply_symm_apply (e s)).symm
  rw [he]
  exact e'.symm.bijective.comp e.bijective

/-- The terms of the internal Hom complex of `P̃` and `L̃` are attached to their modules of global
sections. -/
private lemma isIso_fromTildeΓ_sheafHomComplex (R : CommRingCat.{u})
    (P L : CochainComplex (ModuleCat.{u} R) ℤ)
    [∀ i, Projective (P.X i)] [∀ i, Module.Finite R (P.X i)]
    (hP : {i : ℤ | ¬ IsZero (P.X i)}.Finite) (n : ℤ) :
    IsIso (Scheme.Modules.fromTildeΓ
      ((sheafHomComplex (specSite R) ((tildeCx R).obj P) ((tildeCx R).obj L)).obj.X n)) :=
  isIso_fromTildeΓ_iff.mpr
    ⟨(CochainComplex.HomComplexR R P L).X n,
      ⟨(affineHomDegreeTildeIso R P L hP n).symm⟩⟩

/-- The `n`-th term of the internal Hom complex of `P̃` and `L̃` is the sheaf attached to the `n`-th
term of `Hom_R(P, L)`, by the description of the global sections. -/
private def affineHomCanonicalDegreeIso (R : CommRingCat.{u})
    (P L : CochainComplex (ModuleCat.{u} R) ℤ)
    [∀ i, Projective (P.X i)] [∀ i, Module.Finite R (P.X i)]
    (hP : {i : ℤ | ¬ IsZero (P.X i)}.Finite) (n : ℤ) :
    (sheafHomComplex (specSite R) ((tildeCx R).obj P) ((tildeCx R).obj L)).obj.X n ≅
      (tilde.functor R).obj ((CochainComplex.HomComplexR R P L).X n) := by
  have := isIso_fromTildeΓ_sheafHomComplex R P L hP n
  exact (asIso (Scheme.Modules.fromTildeΓ
      ((sheafHomComplex (specSite R) ((tildeCx R).obj P) ((tildeCx R).obj L)).obj.X n))).symm ≪≫
    (tilde.functor R).mapIso (affineHomSectionsLinearEquiv R P L n).toModuleIso

/-- The inverse of `affineHomCanonicalDegreeIso` takes a Hom cochain `α` to the cochain with
components `(α^{p,q})~`. -/
private lemma affineHomCanonicalDegreeIso_inv_sections (R : CommRingCat.{u})
    (P L : CochainComplex (ModuleCat.{u} R) ℤ)
    [∀ i, Projective (P.X i)] [∀ i, Module.Finite R (P.X i)]
    (hP : {i : ℤ | ¬ IsZero (P.X i)}.Finite)
    (n p q : ℤ) (hpq : p + n = q) (α : CochainComplex.HomComplex.Cochain P L n) :
    (((sheafHomComplex (specSite R) ((tildeCx R).obj P) ((tildeCx R).obj L)).sectionsEquiv ⊤ n
        (((affineHomCanonicalDegreeIso R P L hP n).inv).val.app (op ⊤)
          (tilde.toOpen ((CochainComplex.HomComplexR R P L).X n) ⊤ α))).v p q hpq) =
      (tilde.map (α.v p q hpq)).over ⊤ := by
  let H := sheafHomComplex (specSite R) ((tildeCx R).obj P) ((tildeCx R).obj L)
  let e := affineHomSectionsLinearEquiv R P L n
  let s := ((affineHomCanonicalDegreeIso R P L hP n).inv).val.app (op ⊤)
    (tilde.toOpen ((CochainComplex.HomComplexR R P L).X n) ⊤ α)
  have hc := congrArg (fun k : (CochainComplex.HomComplexR R P L).X n ⟶
      (moduleSpecΓFunctor (R := R)).obj (H.obj.X n) => k α)
    (tilde_adjunction_unit_map_counit (R := R) (H.obj.X n) e.toModuleIso.inv)
  have he : affineHomSectionsLinearMap R P L n s = α := by
    exact (congrArg e hc).trans (e.apply_symm_apply α)
  have hv : (fullyFaithfulTildeOverTop R).preimage ((H.sectionsEquiv ⊤ n s).v p q hpq) =
      α.v p q hpq :=
    (affineHomSectionsLinearMap_v R P L n p q hpq _).symm.trans
      (congrArg (fun z : CochainComplex.HomComplex.Cochain P L n ↦ z.v p q hpq) he)
  exact ((fullyFaithfulTildeOverTop R).map_preimage _).symm.trans (congrArg (tildeTop R).map hv)

/-- Two morphisms from `M̃` are equal if they agree on the global sections given by the elements of
`M`. -/
lemma tildeHom_ext_globalSections (R : CommRingCat.{u}) {M : ModuleCat.{u} R}
    {Q : (Spec R).Modules} (f g : tilde M ⟶ Q)
    (h : ∀ x : M, f.val.app (op ⊤) (tilde.toOpen M ⊤ x) =
      g.val.app (op ⊤) (tilde.toOpen M ⊤ x)) : f = g :=
  ((tilde.adjunction (R := R)).homEquiv M Q).injective (ModuleCat.hom_ext (LinearMap.ext h))

/-- The map `affineHomSectionsLinearMap` commutes with the differentials. -/
lemma affineHomSectionsLinearMap_δ (R : CommRingCat.{u})
    (P L : CochainComplex (ModuleCat.{u} R) ℤ) (n m : ℤ)
    (s : (moduleSpecΓFunctor (R := R)).obj
      ((sheafHomComplex (specSite R) ((tildeCx R).obj P) ((tildeCx R).obj L)).obj.X n)) :
    CochainComplex.HomComplex.δ n m (affineHomSectionsLinearMap R P L n s) =
      affineHomSectionsLinearMap R P L m
        (((moduleSpecΓFunctor (R := R)).map ((sheafHomComplex (specSite R) ((tildeCx R).obj P)
          ((tildeCx R).obj L)).obj.d n m)).hom s) := by
  let H := sheafHomComplex (specSite R) ((tildeCx R).obj P) ((tildeCx R).obj L)
  exact (fullyFaithfulCochainAddEquiv (tildeTop R) (fullyFaithfulTildeOverTop R) P L m).injective
    ((CochainComplex.HomComplex.δ_map _ _ _ _).symm.trans
      ((congrArg (CochainComplex.HomComplex.δ n m) (affineHomSectionsLinearMap_map R P L n s)).trans
        ((H.sectionsEquiv_d ⊤ n m s).symm.trans
          (affineHomSectionsLinearMap_map R P L m _).symm)))

/-- The isomorphisms `affineHomSectionsLinearEquiv` commute with the differentials. -/
lemma affineHomSectionsLinearEquiv_comm (R : CommRingCat.{u})
    (P L : CochainComplex (ModuleCat.{u} R) ℤ) (n m : ℤ) :
    (affineHomSectionsLinearEquiv R P L n).toModuleIso.hom ≫
        (CochainComplex.HomComplexR R P L).d n m =
      (((moduleSpecΓFunctor (R := R)).mapHomologicalComplex (ComplexShape.up ℤ)).obj
          (sheafHomComplex (specSite R) ((tildeCx R).obj P) ((tildeCx R).obj L)).obj).d n m ≫
        (affineHomSectionsLinearEquiv R P L m).toModuleIso.hom :=
  ModuleCat.hom_ext (LinearMap.ext fun s ↦ affineHomSectionsLinearMap_δ R P L n m s)

/-- The complex of global sections of the internal Hom complex of `P̃` and `L̃` is `Hom_R(P, L)`. -/
def affineHomSectionsComplexIso (R : CommRingCat.{u})
    (P L : CochainComplex (ModuleCat.{u} R) ℤ) :
    ((moduleSpecΓFunctor (R := R)).mapHomologicalComplex (ComplexShape.up ℤ)).obj
      (sheafHomComplex (specSite R) ((tildeCx R).obj P) ((tildeCx R).obj L)).obj ≅
      CochainComplex.HomComplexR R P L :=
  HomologicalComplex.Hom.isoOfComponents
    (fun n ↦ (affineHomSectionsLinearEquiv R P L n).toModuleIso)
    (fun n m _ ↦ affineHomSectionsLinearEquiv_comm R P L n m)

/-- The counit `Γ(K)~ ⟶ K` for a complex `K` of `𝒪_{Spec R}`-modules. -/
def fromTildeΓComplex (R : CommRingCat.{u})
    (K : CochainComplex ((Spec R).Modules) ℤ) :
    (tildeCx R).obj
      (((moduleSpecΓFunctor (R := R)).mapHomologicalComplex (ComplexShape.up ℤ)).obj K) ⟶
      K where
  f n := Scheme.Modules.fromTildeΓ (K.X n)
  comm' n m _ := (Scheme.Modules.fromTildeΓNatTrans.naturality (K.d n m)).symm

/-- If the terms of a complex `K` are attached to their modules of global sections, then
`Γ(K)~ ≅ K`. -/
def tildeΓComplexIso (R : CommRingCat.{u})
    (K : CochainComplex ((Spec R).Modules) ℤ)
    (hiso : ∀ n, IsIso (Scheme.Modules.fromTildeΓ (K.X n))) :
    (tildeCx R).obj
      (((moduleSpecΓFunctor (R := R)).mapHomologicalComplex (ComplexShape.up ℤ)).obj K) ≅
      K := by
  have : ∀ n, IsIso ((fromTildeΓComplex R K).f n) := hiso
  have := HomologicalComplex.Hom.isIso_of_components (fromTildeΓComplex R K)
  exact asIso (fromTildeΓComplex R K)

/-! ### The isomorphism of complexes -/

/-- Let `P` be a bounded complex of finite projective `R`-modules and `L` a complex of `R`-modules.
The internal Hom complex of `P̃` and `L̃` is the complex attached to `Hom_R(P, L)`. -/
@[no_expose] def affineHomComplexTildeIso (R : CommRingCat.{u})
    (P L : CochainComplex (ModuleCat.{u} R) ℤ)
    [∀ i, Projective (P.X i)] [∀ i, Module.Finite R (P.X i)]
    (hP : {i : ℤ | ¬ IsZero (P.X i)}.Finite) :
    (sheafHomComplex (specSite R) ((tildeCx R).obj P) ((tildeCx R).obj L)).obj ≅
      (tildeCx R).obj (CochainComplex.HomComplexR R P L) :=
  (tildeΓComplexIso R _
      (fun n ↦ isIso_fromTildeΓ_sheafHomComplex R P L hP n)).symm ≪≫
    (tildeCx R).mapIso (affineHomSectionsComplexIso R P L)

/-- The inverse of `affineHomComplexTildeIso` takes the global section given by a Hom cochain `α` to
the cochain with components `(α^{p,q})~`. -/
theorem affineHomComplexTildeIso_inv_toOpen (R : CommRingCat.{u})
    (P L : CochainComplex (ModuleCat.{u} R) ℤ)
    [∀ i, Projective (P.X i)] [∀ i, Module.Finite R (P.X i)]
    (hP : {i : ℤ | ¬ IsZero (P.X i)}.Finite)
    (n p q : ℤ) (hpq : p + n = q) (α : CochainComplex.HomComplex.Cochain P L n) :
    (((sheafHomComplex (specSite R) ((tildeCx R).obj P) ((tildeCx R).obj L)).sectionsEquiv ⊤ n
        (((affineHomComplexTildeIso R P L hP).inv.f n).val.app (op ⊤)
          (tilde.toOpen ((CochainComplex.HomComplexR R P L).X n) ⊤ α))).v p q hpq) =
      (tilde.map (α.v p q hpq)).over ⊤ :=
  affineHomCanonicalDegreeIso_inv_sections R P L hP n p q hpq α

end AlgebraicGeometry

end

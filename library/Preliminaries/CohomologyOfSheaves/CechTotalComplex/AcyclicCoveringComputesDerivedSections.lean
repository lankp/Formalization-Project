/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/CechTotalComplex/
AcyclicCoveringComputesDerivedSections.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Preliminaries.Categories.Abelian.RightDerivedPostcompose
public import Preliminaries.CohomologyOfSheaves.CechTotalComplex.InjectiveQuasiIso
public import Preliminaries.CohomologyOfSheaves.SectionsExact.LongExactSequence
public import Preliminaries.CohomologyOnSites.Acyclicity.TotallyAcyclicGlobalSections
public import Preliminaries.DerivedCategories.DerivedCategory.CompositionOfRightDerivedFunctors
public import Preliminaries.DerivedCategories.DerivedCategory.InverseLimitHelpers
public import Preliminaries.DerivedCategories.DerivedCategory.RightDerivedFunctorPlusResolution
public import Preliminaries.DerivedCategories.TotalComplexQuasiIsoShift
public import Preliminaries.ModulesOnSites.Sheaf.Abelian
public import Preliminaries.SitesAndSheaves.CechComplex
public import Preliminaries.SitesAndSheaves.SmallSiteSheafification

/-!
# The Čech complex of an acyclic cover

Let `(X, O_X)` be a ringed space, `U` an open cover of `X` and `K` a bounded below complex of
`O_X`-modules whose terms have no higher cohomology on the intersections of members of `U`. A
quasi-isomorphism from `K` to a bounded below complex of injectives induces a quasi-isomorphism of
total Čech complexes.

## Main definitions

* `DCAG.Cech.abelianSections`: the sections of a module over an open subset, as an abelian group.
* `DCAG.Cech.cechSections`, `DCAG.Cech.cechSectionsInt`: the Čech cochains of a fixed degree, as
  functors on modules.

## Main results

* `DCAG.Cech.rightAcyclic_cechSections`: a module without higher cohomology on the intersections of
  members of `U` is right acyclic for the Čech cochains.
* `DCAG.Cech.quasiIso_cechTotalComplexFunctor_map`: the quasi-isomorphism of total Čech complexes.

## References

* [Stacks Project, Tag 0FLH](https://stacks.math.columbia.edu/tag/0FLH)
* [Stacks Project, Tag 08BN](https://stacks.math.columbia.edu/tag/08BN)
* [Stacks Project, Tag 01ET](https://stacks.math.columbia.edu/tag/01ET)
* [Stacks Project, Tag 015C](https://stacks.math.columbia.edu/tag/015C)
* [Stacks Project, Tag 015E](https://stacks.math.columbia.edu/tag/015E)
* [Stacks Project, Tag 0133](https://stacks.math.columbia.edu/tag/0133)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits ComplexShape Opposite TopologicalSpace

universe u

namespace DCAG.Cech

variable (X : TopCat.{u})

attribute [local instance] HasDerivedCategory.standard

attribute [local instance 2000]
  HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

/-- The sections of a sheaf of modules at an object of the site are an additive functor. -/
local instance additive_sheafOfModulesEvaluation
    (R : Sheaf (Opens.grothendieckTopology X) RingCat.{u}) (V : (Opens X)ᵒᵖ) :
    (SheafOfModules.evaluation.{u} R V).Additive :=
  inferInstanceAs (SheafOfModules.forget R ⋙ PresheafOfModules.evaluation R.obj V).Additive

/-- The abelian presheaf underlying a sheaf of modules. It is reducible since it only abbreviates a
composite of forgetful functors. -/
noncomputable abbrev underlyingPresheafFunctor
    (R : Sheaf (Opens.grothendieckTopology X) RingCat.{u}) :
    SheafOfModules.{u} R ⥤ ((Opens X)ᵒᵖ ⥤ AddCommGrpCat.{u}) :=
  SheafOfModules.forget R ⋙ PresheafOfModules.toPresheaf R.obj

/-- The sections over an open subset of the abelian sheaf underlying a sheaf of modules. It is
reducible since it only abbreviates a composite. -/
noncomputable abbrev abelianSections
    (R : Sheaf (Opens.grothendieckTopology X) RingCat.{u}) (V : Opens X) :
    SheafOfModules.{u} R ⥤ AddCommGrpCat.{u} :=
  underlyingPresheafFunctor X R ⋙ (evaluation (Opens X)ᵒᵖ AddCommGrpCat.{u}).obj (op V)

/-- If the cohomology of a module over an open subset is zero in degree `i`, then so are the right
derived functors of its sections as abelian groups. -/
theorem isZero_rightDerived_abelianSections
    {R : Sheaf (Opens.grothendieckTopology X) RingCat.{u}} (V : Opens X)
    (A : SheafOfModules.{u} R) (i : ℕ)
    (h : IsZero (((SheafOfModules.evaluation.{u} R (op V)).rightDerived i).obj A)) :
    IsZero (((abelianSections X R V).rightDerived i).obj A) := by
  have e := (CategoryTheory.Functor.rightDerivedCompIso
    (SheafOfModules.evaluation.{u} R (op V))
    (forget₂ (ModuleCat.{u} (R.obj.obj (op V))) AddCommGrpCat.{u}) i).symm.app A
  exact IsZero.of_iso
    ((forget₂ (ModuleCat.{u} (R.obj.obj (op V))) AddCommGrpCat.{u}).map_isZero h) e.symm

/-- If the cohomology of a module over `V` is zero in degree `i`, then the presheaf of cohomology of
degree `i` is zero at `V`. -/
theorem isZero_rightDerived_underlyingPresheaf_obj
    {R : Sheaf (Opens.grothendieckTopology X) RingCat.{u}} (V : Opens X)
    (A : SheafOfModules.{u} R) (i : ℕ)
    (h : IsZero (((SheafOfModules.evaluation.{u} R (op V)).rightDerived i).obj A)) :
    IsZero ((((underlyingPresheafFunctor X R).rightDerived i).obj A).obj (op V)) := by
  have e := (CategoryTheory.Functor.rightDerivedCompIso
    (underlyingPresheafFunctor X R)
    ((evaluation (Opens X)ᵒᵖ AddCommGrpCat.{u}).obj (op V)) i).symm.app A
  exact IsZero.of_iso (isZero_rightDerived_abelianSections X V A i h) e

/-! ### The Čech cochains in a fixed degree -/

section CechTerm

variable {I : Type u} (U : I → Opens X)

/-- A product of zero objects is zero. -/
private lemma isZero_pi {J : Type u} (f : J → AddCommGrpCat.{u}) (h : ∀ j, IsZero (f j)) :
    IsZero (∏ᶜ f) := by
  rw [IsZero.iff_id_eq_zero]
  refine Limits.Pi.hom_ext _ _ fun j ↦ ?_
  rw [Category.id_comp, Limits.zero_comp]
  exact (h j).eq_of_tgt _ _

/-- The family of the sections of an abelian presheaf over the intersections of `n + 1` members of
the cover. -/
noncomputable def cechFamilyFunctor (n : ℕ) :
    ((Opens X)ᵒᵖ ⥤ AddCommGrpCat.{u}) ⥤
      (Discrete (Fin (n + 1) → I) ⥤ AddCommGrpCat.{u}) where
  obj P := Discrete.functor fun x ↦ P.obj (op (∏ᶜ (U ∘ x)))
  map α := Discrete.natTrans fun x ↦ α.app (op (∏ᶜ (U ∘ x.as)))
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The Čech cochains of degree `n` of an abelian presheaf. It is reducible since it only
abbreviates a composite. -/
noncomputable abbrev cechTermFunctorAb (n : ℕ) :
    ((Opens X)ᵒᵖ ⥤ AddCommGrpCat.{u}) ⥤ AddCommGrpCat.{u} :=
  CategoryTheory.cechComplexFunctor (A := AddCommGrpCat.{u}) U ⋙
    HomologicalComplex.eval AddCommGrpCat.{u} (up ℕ) n

/-- The Čech cochains of degree `n` are the product of the sections over the intersections of
`n + 1` members of the cover. -/
noncomputable def cechTermIsoFamily (n : ℕ) :
    cechTermFunctorAb X U n ≅ cechFamilyFunctor X U n ⋙ lim :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) fun _ ↦ rfl

instance preservesFiniteLimits_cechFamilyFunctor (n : ℕ) :
    PreservesFiniteLimits (cechFamilyFunctor X U n) :=
  preservesFiniteLimits_of_evaluation _ fun j ↦ inferInstanceAs (PreservesFiniteLimits
    ((evaluation (Opens X)ᵒᵖ AddCommGrpCat.{u}).obj (op (∏ᶜ (U ∘ j.as)))))

instance preservesFiniteColimits_cechFamilyFunctor (n : ℕ) :
    PreservesFiniteColimits (cechFamilyFunctor X U n) :=
  preservesFiniteColimits_of_evaluation _ fun j ↦ inferInstanceAs (PreservesFiniteColimits
    ((evaluation (Opens X)ᵒᵖ AddCommGrpCat.{u}).obj (op (∏ᶜ (U ∘ j.as)))))

instance preservesFiniteLimits_cechTermFunctorAb (n : ℕ) :
    PreservesFiniteLimits (cechTermFunctorAb X U n) :=
  preservesFiniteLimits_of_natIso (cechTermIsoFamily X U n).symm

instance preservesFiniteColimits_cechTermFunctorAb (n : ℕ) :
    PreservesFiniteColimits (cechTermFunctorAb X U n) :=
  preservesFiniteColimits_of_natIso (cechTermIsoFamily X U n).symm

instance additive_cechTermFunctorAb (n : ℕ) : (cechTermFunctorAb X U n).Additive :=
  have : (cechTermFunctorAb X U n).PreservesZeroMorphisms :=
    Functor.preservesZeroMorphisms_of_preserves_terminal_object
  Functor.additive_of_preserves_binary_products _

instance preservesHomology_cechTermFunctorAb (n : ℕ) :
    (cechTermFunctorAb X U n).PreservesHomology :=
  Functor.preservesHomologyOfExact _

/-- The Čech cochains of degree `n` of a sheaf of modules. It is reducible since it only abbreviates
a composite. -/
noncomputable abbrev cechSections
    (R : Sheaf (Opens.grothendieckTopology X) RingCat.{u}) (n : ℕ) :
    SheafOfModules.{u} R ⥤ AddCommGrpCat.{u} :=
  underlyingPresheafFunctor X R ⋙ cechTermFunctorAb X U n

/-- A sheaf of modules without higher cohomology on the intersections of members of the cover is
right acyclic for the Čech cochains of every degree. -/
theorem rightAcyclic_cechSections
    (R : Sheaf (Opens.grothendieckTopology X) RingCat.{u}) (n : ℕ)
    (A : SheafOfModules.{u} R)
    (h : ∀ (s : Fin (n + 1) → I) (i : ℕ), 0 < i →
      IsZero (((SheafOfModules.evaluation.{u} R (op (⨅ k, U (s k)))).rightDerived i).obj A)) :
    (cechSections X U R n).rightAcyclic A := by
  rw [CategoryTheory.rightAcyclic_iff_isZero_rightDerived]
  intro i hi
  have e := (CategoryTheory.Functor.rightDerivedCompIso
    (underlyingPresheafFunctor X R) (cechTermFunctorAb X U n) i).symm.app A
  refine IsZero.of_iso ?_ e.symm
  refine isZero_pi _ fun x ↦ ?_
  have hz := h x i hi
  rw [← DCAG.CategoryTheory.CechComplex.inter_eq_iInf U x] at hz
  exact isZero_rightDerived_underlyingPresheaf_obj X _ A i hz

/-! ### The columns of the Čech bicomplex -/

/-- The Čech cochains of a sheaf of modules of a degree in `ℤ`. It is reducible since it only
abbreviates a composite. -/
noncomputable abbrev cechSectionsInt
    (R : Sheaf (Opens.grothendieckTopology X) RingCat.{u}) (p : ℤ) :
    SheafOfModules.{u} R ⥤ AddCommGrpCat.{u} :=
  underlyingPresheafFunctor X R ⋙ cechComplexFunctorInt U ⋙
    HomologicalComplex.eval AddCommGrpCat.{u} (up ℤ) p

/-- The Čech cochains of degree `n ≥ 0` do not depend on the indexing by `ℕ` or `ℤ`. -/
noncomputable def cechSectionsIntIso
    (R : Sheaf (Opens.grothendieckTopology X) RingCat.{u}) {n : ℕ} {p : ℤ}
    (hp : embeddingUpNat.f n = p) :
    cechSectionsInt X U R p ≅ cechSections X U R n :=
  Functor.isoWhiskerLeft (underlyingPresheafFunctor X R ⋙
      CategoryTheory.cechComplexFunctor (A := AddCommGrpCat.{u}) U)
    (embeddingUpNat.extendFunctorCompEvalIso AddCommGrpCat.{u} hp)

/-- The Čech cochains of negative degree are zero. -/
private lemma isZero_cechSectionsInt_obj
    (R : Sheaf (Opens.grothendieckTopology X) RingCat.{u}) (p : ℤ) (hp : p < 0)
    (M : CochainComplex (SheafOfModules.{u} R) ℤ) :
    IsZero (((cechSectionsInt X U R p).mapHomologicalComplex (up ℤ)).obj M) := by
  rw [IsZero.iff_id_eq_zero]
  refine HomologicalComplex.hom_ext _ _ fun q ↦ ?_
  refine (HomologicalComplex.isZero_extend_X
    ((CategoryTheory.cechComplexFunctor U).obj ((underlyingPresheafFunctor X R).obj (M.X q)))
    embeddingUpNat p fun i ↦ ?_).eq_of_src _ _
  have hi : embeddingUpNat.f i = (i : ℤ) := rfl
  rw [hi]
  lia

/-- The columns of the Čech bicomplex are the Čech cochains of a fixed degree of the terms of the
complex. -/
lemma cechBicomplexFunctor_map_f
    (R : Sheaf (Opens.grothendieckTopology X) RingCat.{u})
    {K L : CochainComplex (SheafOfModules.{u} R) ℤ} (φ : K ⟶ L) (p : ℤ) :
    ((cechBicomplexFunctor U).map ((underlyingPresheafComplexFunctor X R).map φ)).f p =
      ((cechSectionsInt X U R p).mapHomologicalComplex (up ℤ)).map φ :=
  rfl

/-- The Čech cochains of degree `n` preserve a quasi-isomorphism of bounded below complexes whose
source has no higher cohomology on the intersections of members of the cover and whose target has
injective terms. -/
theorem quasiIso_cechSections_map
    (R : Sheaf (Opens.grothendieckTopology X) RingCat.{u}) (n : ℕ)
    {K L : CochainComplex (SheafOfModules.{u} R) ℤ} (φ : K ⟶ L) [QuasiIso φ]
    (hK : CochainComplex.plus _ K) (hL : CochainComplex.plus _ L)
    (hLinj : ∀ q : ℤ, Injective (L.X q))
    (hacyclic : ∀ (s : Fin (n + 1) → I) (q : ℤ) (i : ℕ), 0 < i →
      IsZero (((SheafOfModules.evaluation.{u} R
        (op (⨅ k, U (s k)))).rightDerived i).obj (K.X q))) :
    QuasiIso (((cechSections X U R n).mapHomologicalComplex (up ℤ)).map φ) :=
  Functor.quasiIso_mapHomologicalComplex_of_rightAcyclic _ φ hK hL
    (fun q ↦ rightAcyclic_cechSections X U R n (K.X q) fun s i hi ↦ hacyclic s q i hi)
    (fun q ↦ have := hLinj q; Functor.rightAcyclic_of_injective _ _)

/-- The statement of `quasiIso_cechSections_map` for degrees in `ℤ`. -/
theorem quasiIso_cechSectionsInt_map
    (R : Sheaf (Opens.grothendieckTopology X) RingCat.{u}) (p : ℤ)
    {K L : CochainComplex (SheafOfModules.{u} R) ℤ} (φ : K ⟶ L) [QuasiIso φ]
    (hK : CochainComplex.plus _ K) (hL : CochainComplex.plus _ L)
    (hLinj : ∀ q : ℤ, Injective (L.X q))
    (hacyclic : ∀ (n : ℕ) (s : Fin (n + 1) → I) (q : ℤ) (i : ℕ), 0 < i →
      IsZero (((SheafOfModules.evaluation.{u} R
        (op (⨅ k, U (s k)))).rightDerived i).obj (K.X q))) :
    QuasiIso (((cechSectionsInt X U R p).mapHomologicalComplex (up ℤ)).map φ) := by
  rcases lt_or_ge p 0 with hneg | hpos
  · have hzero := isZero_cechSectionsInt_obj X U R p hneg
    have hiso : IsIso (((cechSectionsInt X U R p).mapHomologicalComplex (up ℤ)).map φ) := by
      have he : ((cechSectionsInt X U R p).mapHomologicalComplex (up ℤ)).map φ =
          ((hzero K).iso (hzero L)).hom := (hzero K).eq_of_src _ _
      rw [he]
      infer_instance
    infer_instance
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hpos
    have hq := quasiIso_cechSections_map X U R n φ hK hL hLinj (fun s q i hi ↦
      hacyclic n s q i hi)
    let α := NatIso.mapHomologicalComplex
      (cechSectionsIntIso X U R (n := n) (p := (n : ℤ)) rfl) (up ℤ)
    have hnat : ((cechSectionsInt X U R (n : ℤ)).mapHomologicalComplex (up ℤ)).map φ =
        α.hom.app K ≫ ((cechSections X U R n).mapHomologicalComplex (up ℤ)).map φ ≫
          α.inv.app L := by
      rw [← Category.assoc, ← α.hom.naturality φ, Category.assoc, α.hom_inv_id_app,
        Category.comp_id]
    rw [hnat]
    infer_instance

/-- The Čech bicomplex of a complex of modules is zero in negative Čech degree. -/
lemma isZero_cechBicomplex_X
    (R : Sheaf (Opens.grothendieckTopology X) RingCat.{u})
    (K : CochainComplex (SheafOfModules.{u} R) ℤ) (p : ℤ) (hp : p < 0) :
    IsZero (((cechBicomplexFunctor U).obj
      ((underlyingPresheafComplexFunctor X R).obj K)).X p) :=
  isZero_cechSectionsInt_obj X U R p hp K

/-- The Čech bicomplex of a complex of modules is zero in the degrees in which the complex is
zero. -/
lemma isZero_cechBicomplex_X_X
    (R : Sheaf (Opens.grothendieckTopology X) RingCat.{u})
    (K : CochainComplex (SheafOfModules.{u} R) ℤ) (p q : ℤ) (hq : IsZero (K.X q)) :
    IsZero ((((cechBicomplexFunctor U).obj
      ((underlyingPresheafComplexFunctor X R).obj K)).X p).X q) :=
  Functor.map_isZero (cechSectionsInt X U R p) hq

/-! ### From the columns to the total complex -/

/-- A quasi-isomorphism of bounded below complexes whose source has no higher cohomology on the
intersections of members of the cover and whose target has injective terms induces a
quasi-isomorphism of total Čech complexes. -/
theorem quasiIso_cechTotalComplexFunctor_map
    (R : Sheaf (Opens.grothendieckTopology X) RingCat.{u})
    {K L : CochainComplex (SheafOfModules.{u} R) ℤ} (φ : K ⟶ L) [QuasiIso φ]
    (hK : CochainComplex.plus _ K) (hL : CochainComplex.plus _ L) (a : ℤ)
    (hKz : ∀ q : ℤ, q < a → IsZero (K.X q)) (hLz : ∀ q : ℤ, q < a → IsZero (L.X q))
    (hLinj : ∀ q : ℤ, Injective (L.X q))
    (hacyclic : ∀ (n : ℕ) (s : Fin (n + 1) → I) (q : ℤ) (i : ℕ), 0 < i →
      IsZero (((SheafOfModules.evaluation.{u} R
        (op (⨅ k, U (s k)))).rightDerived i).obj (K.X q))) :
    QuasiIso ((cechTotalComplexFunctor U).map
      ((underlyingPresheafComplexFunctor X R).map φ)) := by
  refine DCAG.TotalComplexQuasiIso.quasiIso_total_map_of_lowerBound _ 0 a
    (fun p q hq ↦ isZero_cechBicomplex_X_X X U R K p q (hKz q hq))
    (fun p hp ↦ isZero_cechBicomplex_X X U R K p hp)
    (fun p q hq ↦ isZero_cechBicomplex_X_X X U R L p q (hLz q hq))
    (fun p hp ↦ isZero_cechBicomplex_X X U R L p hp) fun p ↦ ?_
  rw [cechBicomplexFunctor_map_f]
  exact quasiIso_cechSectionsInt_map X U R p φ hK hL hLinj hacyclic

end CechTerm

end DCAG.Cech

end

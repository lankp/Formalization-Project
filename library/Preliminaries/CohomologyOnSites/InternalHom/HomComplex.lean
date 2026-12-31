/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/InternalHom/HomComplex.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings and proofs.
-/
module

public import Mathlib.CategoryTheory.Preadditive.Yoneda.Limits
public import Mathlib.Algebra.Category.Grp.Ulift
public import Mathlib.Algebra.Homology.HomotopyCategory.HomComplexCohomology
public import Mathlib.CategoryTheory.Sites.GlobalSections
public import Preliminaries.CohomologyOnSites.Slice.RestrictionOfComplexes
public import Preliminaries.ModulesOnSites.Presheaf.InternalHomVariance
public import Preliminaries.ModulesOnSites.Presheaf.RingPresheaf
import Mathlib.Algebra.Category.ModuleCat.Products
import Preliminaries.Tags.StacksAttribute

/-!
# The internal Hom complex of complexes of modules on a ringed site

Let `(C, O)` be a ringed site and let `L`, `M` be complexes of `O`-modules. Their internal Hom
complex `SheafHom(L, M)` is the complex of `O`-modules with
`SheafHom(L, M)^n = ∏_{p + n = q} SheafHom(L^p, M^q)` and `d(f) = d_M ∘ f - (-1)^n f ∘ d_L`. Its
sections over `U` are the Hom complex of the restrictions `L|_U` and `M|_U`, and its global sections
are the Hom complex of `L` and `M`. So

* `H^n(Γ(U, SheafHom(L, M))) = Hom_{K(O|_U)}(L|_U, M|_U[n])`;
* `H^n(Γ(C, SheafHom(L, M))) = Hom_{K(O)}(L, M[n])`.

## Main definitions

* `AlgebraicGeometry.RingedSite.internalHomSheaf`: the sheaf `SheafHom(A, B)` of two `O`-modules.
* `AlgebraicGeometry.RingedSite.abelianGlobalSectionsFunctor`: the global sections of a sheaf of
  abelian groups, as compatible families of sections.
* `AlgebraicGeometry.RingedSite.sectionComplex`,
  `AlgebraicGeometry.RingedSite.globalSectionsComplex`: the complexes of sections of a complex of
  `O`-modules over an object and over the site.
* `AlgebraicGeometry.RingedSite.SheafHomComplex`: a complex of `O`-modules with identifications of
  its sections with the Hom complexes of the restrictions.
* `AlgebraicGeometry.RingedSite.sheafHomComplex`: the internal Hom complex.

## Main results

* `AlgebraicGeometry.RingedSite.sheafHomComplexSectionHomologyEquivHomotopyCategory`: the
  cohomology of the sections of `SheafHom(L, M)` over `U`.
* `AlgebraicGeometry.RingedSite.sheafHomComplexHomologyEquivHomotopyCategory`: the cohomology of
  the global sections of `SheafHom(L, M)`.

## Implementation notes

The identification of the global sections is part of `SheafHomComplex`, since the site need not have
a final object. The objects, the morphisms, the sections of `O` and the sections of the modules have
independent universes.

The internal Hom presheaf is defined over `DCAG.ringPresheaf X.O.obj`, which equals
`(ringSheaf X.O).obj` by
definition, but not reducibly; `valOf` and `homOf` pass from the one to the other.

## References

* [Stacks Project, Tag 0A8X](https://stacks.math.columbia.edu/tag/0A8X)
* [Stacks Project, Tag 0A8Y](https://stacks.math.columbia.edu/tag/0A8Y)
* [Stacks Project, Tag 0A8Z](https://stacks.math.columbia.edu/tag/0A8Z)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CochainComplex.HomComplex DCAG.SheafOfModules.Tensor
  Opposite

universe m u v w i

namespace AlgebraicGeometry.RingedSite

/-! ### The internal Hom sheaf -/

/-- The presheaf of modules underlying `A`, over `DCAG.ringPresheaf X.O.obj`. -/
abbrev valOf (X : RingedSite.{u, v, w}) (A : SheafOfModules.{m} (ringSheaf X.O)) :
    PresheafOfModules.{m} (DCAG.ringPresheaf X.O.obj) := A.val

/-- The morphism of presheaves of modules underlying `f`, over `DCAG.ringPresheaf X.O.obj`. -/
abbrev homOf (X : RingedSite.{u, v, w}) {A B : SheafOfModules.{m} (ringSheaf X.O)} (f : A ⟶ B) :
    valOf X A ⟶ valOf X B := f.val

variable (X : RingedSite.{u, v, w})

/-- The internal Hom sheaf `SheafHom(A, B)` of two `O`-modules, whose sections over `U` are the
morphisms `A|_U ⟶ B|_U`. -/
def internalHomSheaf (A B : SheafOfModules.{m} (ringSheaf X.O)) :
    SheafOfModules.{max u v m} (ringSheaf X.O) where
  val := internalHom X.O.obj (valOf X A) (valOf X B)
  isSheaf := internalHom_isSheaf X.O.obj A.val B.val B.isSheaf

/-- The internal Hom sheaf into a zero module is zero. -/
theorem internalHomSheaf_isZero_of_isZero_target
    {A B : SheafOfModules.{m} (ringSheaf X.O)} (hB : IsZero B) :
    IsZero (internalHomSheaf X A B) := by
  apply (IsZero.iff_id_eq_zero _).2
  ext U s
  have hz := (SheafOfModules.overFunctor (ringSheaf X.O) U.unop).map_isZero hB
  exact congrArg SheafOfModules.Hom.val
    (hz.eq_of_tgt (⟨s⟩ : A.over U.unop ⟶ B.over U.unop)
      ⟨(0 : (internalHomSheaf X A B).val.obj U)⟩)

/-- Postcomposition with `f : B ⟶ C`, as a morphism `SheafHom(A, B) ⟶ SheafHom(A, C)`. -/
def internalHomPost {A B C : SheafOfModules.{m} (ringSheaf X.O)} (f : B ⟶ C) :
    internalHomSheaf X A B ⟶ internalHomSheaf X A C :=
  ⟨DCAG.PresheafOfModules.InternalHom.internalHomMapRight X.O.obj A.val f.val⟩

/-- Precomposition with `f : A ⟶ B`, as a morphism `SheafHom(B, C) ⟶ SheafHom(A, C)`. -/
def internalHomPre {A B C : SheafOfModules.{m} (ringSheaf X.O)} (f : A ⟶ B) :
    internalHomSheaf X B C ⟶ internalHomSheaf X A C :=
  ⟨DCAG.PresheafOfModules.InternalHom.internalHomMapLeft X.O.obj f.val⟩

/-- Postcomposition with `f` followed by postcomposition with `g` is postcomposition with
`f ≫ g`. -/
theorem internalHomPost_comp (A : SheafOfModules.{m} (ringSheaf X.O))
    {B C D : SheafOfModules.{m} (ringSheaf X.O)} (f : B ⟶ C) (g : C ⟶ D) :
    internalHomPost X (A := A) f ≫ internalHomPost X (A := A) g =
      internalHomPost X (A := A) (f ≫ g) :=
  rfl

/-- Precomposition with `g` followed by precomposition with `f` is precomposition with `f ≫ g`. -/
lemma internalHomPre_comp {A B C D : SheafOfModules.{m} (ringSheaf X.O)} (f : A ⟶ B) (g : B ⟶ C) :
    internalHomPre X (C := D) g ≫ internalHomPre X (C := D) f =
      internalHomPre X (C := D) (f ≫ g) :=
  rfl

private theorem internalHomPre_comp_internalHomPost
    {A B C D : SheafOfModules.{m} (ringSheaf X.O)} (f : A ⟶ B) (g : C ⟶ D) :
    internalHomPre X (C := C) f ≫ internalHomPost X (A := A) g =
      internalHomPost X (A := B) g ≫ internalHomPre X (C := D) f :=
  rfl

private theorem internalHomPost_zero (A B C : SheafOfModules.{m} (ringSheaf X.O)) :
    internalHomPost X (A := A) (0 : B ⟶ C) = 0 :=
  rfl

private theorem internalHomPre_zero {A B C : SheafOfModules.{m} (ringSheaf X.O)} :
    internalHomPre X (C := C) (0 : A ⟶ B) = 0 := by
  exact SheafOfModules.hom_ext <| PresheafOfModules.hom_ext fun U ↦ ModuleCat.hom_ext <|
    LinearMap.ext fun (a : (restrFun X.O.obj U.unop).obj (valOf X B) ⟶
      (restrFun X.O.obj U.unop).obj (valOf X C)) ↦
        PresheafOfModules.hom_ext fun V ↦ ModuleCat.hom_ext <| LinearMap.ext fun _ ↦
          map_zero (a.app V).hom

/-! ### The complex -/

section Complex

variable (L M : CochainComplex (SheafOfModules.{m} (ringSheaf X.O)) ℤ)

/-- The term `∏_{p + n = q} SheafHom(L^p, M^q)` of degree `n`. -/
private abbrev sheafHomTerm (n : ℤ) : SheafOfModules.{max u v m} (ringSheaf X.O) :=
  ∏ᶜ fun t : Triplet n ↦ internalHomSheaf X (L.X t.p) (M.X t.q)

/-- The projection of `∏_{p + n = q} SheafHom(L^p, M^q)` to the factor of `t`. -/
private abbrev sheafHomProj {n : ℤ} (t : Triplet n) :
    sheafHomTerm X L M n ⟶ internalHomSheaf X (L.X t.p) (M.X t.q) :=
  Pi.π (fun t : Triplet n ↦ internalHomSheaf X (L.X t.p) (M.X t.q)) t

/-- The differential of the internal Hom complex. -/
private def sheafHomDifferential (n : ℤ) : sheafHomTerm X L M n ⟶ sheafHomTerm X L M (n + 1) :=
  Pi.lift fun t : Triplet (n + 1) ↦
    sheafHomProj X L M (n := n) ⟨t.p, t.q - 1, by have := t.hpq; lia⟩ ≫
      internalHomPost X (M.d (t.q - 1) t.q) +
    (n + 1).negOnePow •
      (sheafHomProj X L M (n := n) ⟨t.p + 1, t.q, by have := t.hpq; lia⟩ ≫
        internalHomPre X (L.d t.p (t.p + 1)))

private theorem sheafHomDifferential_comp_proj (n : ℤ) (t : Triplet (n + 1)) :
    sheafHomDifferential X L M n ≫ sheafHomProj X L M t =
      sheafHomProj X L M (n := n) ⟨t.p, t.q - 1, by have := t.hpq; lia⟩ ≫
        internalHomPost X (M.d (t.q - 1) t.q) +
      (n + 1).negOnePow •
        (sheafHomProj X L M (n := n) ⟨t.p + 1, t.q, by have := t.hpq; lia⟩ ≫
          internalHomPre X (L.d t.p (t.p + 1))) :=
  Pi.lift_comp_π _ _

private theorem sheafHomDifferential_comp_sheafHomDifferential (n : ℤ) :
    sheafHomDifferential X L M n ≫ sheafHomDifferential X L M (n + 1) = 0 := by
  refine Pi.hom_ext _ _ fun t ↦ ?_
  rw [Category.assoc]
  simp only [sheafHomDifferential_comp_proj, Preadditive.comp_add, Preadditive.add_comp,
    Units.smul_def, Preadditive.comp_zsmul, Preadditive.zsmul_comp, Category.assoc,
    reassoc_of% sheafHomDifferential_comp_proj, internalHomPost_comp,
    internalHomPre_comp_internalHomPost, internalHomPre_comp, M.d_comp_d, L.d_comp_d,
    internalHomPost_zero, internalHomPre_zero, Int.negOnePow_succ, Units.val_neg,
    comp_zero]
  simp

/-- The internal Hom complex of `L` and `M`. -/
private abbrev sheafHomComplexObj : CochainComplex (SheafOfModules.{max u v m} (ringSheaf X.O)) ℤ :=
  CochainComplex.of (sheafHomTerm X L M) (sheafHomDifferential X L M)
    (sheafHomDifferential_comp_sheafHomDifferential X L M)

end Complex

/-! ### Complexes of sections -/

/-- The global sections of a sheaf of abelian groups, as the compatible families of sections. -/
@[sga "4½ Arcata 1.6.5"]
def abelianGlobalSectionsFunctor :
    Sheaf X.J AddCommGrpCat.{m} ⥤ AddCommGrpCat.{max u m} where
  obj F := AddCommGrpCat.of
    (show AddSubgroup (∀ U, F.obj.obj U) from
      AddGrpCat.sectionsAddSubgroup (F.obj ⋙ forget₂ AddCommGrpCat AddGrpCat))
  map f := AddCommGrpCat.ofHom
    { toFun := fun s ↦ ⟨fun U ↦ f.hom.app U (s.val U), by
        intro U V g
        exact (ConcreteCategory.congr_hom (f.hom.naturality g) (s.val U)).symm.trans
          (congrArg (f.hom.app V) (s.property g))⟩
      map_zero' := by ext U; exact map_zero _
      map_add' := by intros; ext U; exact map_add _ _ _ }
  map_id _ := by ext s U; rfl
  map_comp _ _ := by ext s U; rfl

/-- The global sections of sheaves of abelian groups are an additive functor. -/
instance abelianGlobalSectionsFunctor_additive :
    (abelianGlobalSectionsFunctor.{m} X).Additive where
  map_add := by intros; ext s; rfl

/-- The complex of sheaves of abelian groups underlying a complex of `O`-modules. -/
abbrev underlyingComplex (K : CochainComplex (SheafOfModules.{m} (ringSheaf X.O)) ℤ) :
    CochainComplex (Sheaf X.J AddCommGrpCat.{m}) ℤ :=
  ((SheafOfModules.toSheaf (ringSheaf X.O)).mapHomologicalComplex (ComplexShape.up ℤ)).obj K

/-- The complex of the global sections of a complex of `O`-modules. -/
abbrev globalSectionsComplex (K : CochainComplex (SheafOfModules.{m} (ringSheaf X.O)) ℤ) :
    CochainComplex AddCommGrpCat.{max u m} ℤ :=
  ((abelianGlobalSectionsFunctor X).mapHomologicalComplex (ComplexShape.up ℤ)).obj
    (underlyingComplex X K)

/-- The complex of the sections over `U` of a complex of `O`-modules. -/
abbrev sectionComplex (K : CochainComplex (SheafOfModules.{m} (ringSheaf X.O)) ℤ) (U : X.C) :
    CochainComplex AddCommGrpCat.{m} ℤ :=
  ((sheafToPresheaf X.J AddCommGrpCat.{m} ⋙
      (evaluation X.Cᵒᵖ AddCommGrpCat.{m}).obj (op U)).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj (underlyingComplex X K)

/-! ### Sections of the terms -/

section Sections

variable {X}

/-- The sections over `U` of a product of `O`-modules are the families of sections of the
factors. -/
private def sectionsPiEquiv {I : Type} (F : I → SheafOfModules.{m} (ringSheaf X.O))
    (U : X.Cᵒᵖ) : (∏ᶜ F).val.obj U ≃+ ∀ i, (F i).val.obj U :=
  (PreservesProduct.iso (SheafOfModules.evaluation (ringSheaf X.O) U) F ≪≫
    ModuleCat.piIsoPi fun i ↦
      (SheafOfModules.evaluation (ringSheaf X.O) U).obj (F i)).toLinearEquiv.toAddEquiv

private theorem sectionsPiEquiv_apply {I : Type}
    (F : I → SheafOfModules.{m} (ringSheaf X.O)) (U : X.Cᵒᵖ) (s : (∏ᶜ F).val.obj U)
    (i : I) : sectionsPiEquiv F U s i = (Pi.π F i).val.app U s := by
  have h : (PreservesProduct.iso (SheafOfModules.evaluation (ringSheaf X.O) U) F ≪≫
      ModuleCat.piIsoPi fun i ↦ (SheafOfModules.evaluation (ringSheaf X.O) U).obj (F i)).hom ≫
        ModuleCat.ofHom (LinearMap.proj i) =
      (SheafOfModules.evaluation (ringSheaf X.O) U).map (Pi.π F i) := by
    rw [Iso.trans_hom, Category.assoc]
    exact (congrArg _ (ModuleCat.piIsoPi_hom_ker_subtype
      (fun i ↦ (SheafOfModules.evaluation (ringSheaf X.O) U).obj (F i)) i)).trans
        (piComparison_comp_π _ _ i)
  exact ConcreteCategory.congr_hom h s

private theorem sectionsPiEquiv_restrict {I : Type}
    (F : I → SheafOfModules.{m} (ringSheaf X.O)) {U V : X.Cᵒᵖ} (f : U ⟶ V)
    (s : (∏ᶜ F).val.obj U) (i : I) :
    sectionsPiEquiv F V ((∏ᶜ F).val.map f s) i = (F i).val.map f (sectionsPiEquiv F U s i) :=
  (sectionsPiEquiv_apply F V _ i).trans <|
    (PresheafOfModules.naturality_apply (Pi.π F i).val f s).trans <|
      congrArg ((F i).val.map f) (sectionsPiEquiv_apply F U s i).symm

/-- The global sections of a product of `O`-modules are the families of global sections of the
factors. -/
private def globalSectionsPiEquiv {I : Type}
    (F : I → SheafOfModules.{m} (ringSheaf X.O)) :
    (abelianGlobalSectionsFunctor X).obj ((SheafOfModules.toSheaf _).obj (∏ᶜ F)) ≃+
      ∀ i, (abelianGlobalSectionsFunctor X).obj ((SheafOfModules.toSheaf _).obj (F i)) where
  toFun s i := (abelianGlobalSectionsFunctor X).map ((SheafOfModules.toSheaf _).map (Pi.π F i)) s
  invFun t := ⟨fun U ↦ (sectionsPiEquiv F U).symm fun i ↦ (t i).val U, fun {U V} f ↦ by
    refine (sectionsPiEquiv F V).injective (funext fun i ↦ ?_)
    exact (sectionsPiEquiv_restrict F f _ i).trans <|
      (congrArg ((F i).val.map f) (congrFun ((sectionsPiEquiv F U).apply_symm_apply _) i)).trans <|
        ((t i).property f).trans
          (congrFun ((sectionsPiEquiv F V).apply_symm_apply fun i ↦ (t i).val V) i).symm⟩
  left_inv s := Subtype.ext <| funext fun U ↦ (sectionsPiEquiv F U).symm_apply_eq.2 <|
    funext fun i ↦ (sectionsPiEquiv_apply F U (s.val U) i).symm
  right_inv t := funext fun i ↦ Subtype.ext <| funext fun U ↦
    (sectionsPiEquiv_apply F U _ i).symm.trans
      (congrFun ((sectionsPiEquiv F U).apply_symm_apply _) i)
  map_add' s t := funext fun i ↦ map_add _ s t

/-- The sections of `SheafHom(A, B)` over `U` are the morphisms `A|_U ⟶ B|_U`. -/
private def internalHomSectionsEquiv (A B : SheafOfModules.{m} (ringSheaf X.O)) (U : X.C) :
    (internalHomSheaf X A B).val.obj (op U) ≃+ (A.over U ⟶ B.over U) where
  toFun f := ⟨f⟩
  invFun f := f.val
  map_add' _ _ := rfl

/-- The components of a compatible family of sections of `SheafHom(A, B)` are determined by their
values at the identities. -/
private theorem internalHomGlobalSection_app {A B : SheafOfModules.{m} (ringSheaf X.O)}
    (s : (abelianGlobalSectionsFunctor X).obj
      ((SheafOfModules.toSheaf _).obj (internalHomSheaf X A B)))
    {U V : X.C} (f : V ⟶ U) (a : A.val.obj (op V)) :
    (internalHomSectionsEquiv A B V (s.val (op V))).val.app (op (Over.mk (𝟙 V))) a =
      (internalHomSectionsEquiv A B U (s.val (op U))).val.app (op (Over.mk f)) a := by
  rw [← s.property f.op]
  exact congrArg (fun g : V ⟶ U ↦ (show B.val.obj (op V) from
    (internalHomSectionsEquiv A B U (s.val (op U))).val.app (op (Over.mk g)) a))
    (Category.id_comp f)

/-- The global sections of `SheafHom(A, B)` are the morphisms `A ⟶ B`. -/
private def internalHomGlobalSectionsEquiv (A B : SheafOfModules.{m} (ringSheaf X.O)) :
    (abelianGlobalSectionsFunctor X).obj
        ((SheafOfModules.toSheaf _).obj (internalHomSheaf X A B)) ≃+ (A ⟶ B) where
  toFun s := ⟨{
    app := fun U ↦ (internalHomSectionsEquiv A B U.unop (s.val U)).val.app
      (op (Over.mk (𝟙 U.unop)))
    naturality := fun {U V} f ↦ ModuleCat.hom_ext <| LinearMap.ext fun a ↦
      (internalHomGlobalSection_app s f.unop _).trans (PresheafOfModules.naturality_apply
        (internalHomSectionsEquiv A B U.unop (s.val U)).val
        (Over.homMk f.unop : Over.mk f.unop ⟶ Over.mk (𝟙 U.unop)).op a) }⟩
  invFun f := ⟨fun U ↦ (internalHomSectionsEquiv A B U.unop).symm (f.over U.unop), fun _ ↦ rfl⟩
  left_inv s := Subtype.ext <| funext fun U ↦ (internalHomSectionsEquiv A B U.unop).injective <|
    SheafOfModules.hom_ext <| PresheafOfModules.hom_ext fun V ↦ ModuleCat.hom_ext <|
      LinearMap.ext fun a ↦ internalHomGlobalSection_app s V.unop.hom a
  right_inv _ := rfl
  map_add' _ _ := rfl

variable (L M : CochainComplex (SheafOfModules.{m} (ringSheaf X.O)) ℤ)

/-- The sections over `U` of the internal Hom complex in degree `n` are the cochains of degree `n`
from `L|_U` to `M|_U`. -/
private def sheafHomTermSectionsEquiv (U : X.C) (n : ℤ) :
    (sheafHomTerm X L M n).val.obj (op U) ≃+
      Cochain (restrictComplex X L U) (restrictComplex X M U) n :=
  (sectionsPiEquiv _ (op U)).trans <|
    AddEquiv.piCongrRight fun t : Triplet n ↦ internalHomSectionsEquiv (L.X t.p) (M.X t.q) U

private theorem sheafHomTermSectionsEquiv_v {U : X.C} {n : ℤ}
    (s : (sheafHomTerm X L M n).val.obj (op U)) (p q : ℤ) (h : p + n = q) :
    (sheafHomTermSectionsEquiv L M U n s).v p q h =
      internalHomSectionsEquiv _ _ U ((sheafHomProj X L M ⟨p, q, h⟩).val.app (op U) s) :=
  congrArg (internalHomSectionsEquiv _ _ U) (sectionsPiEquiv_apply _ _ s (⟨p, q, h⟩ : Triplet n))

/-- The global sections of the internal Hom complex in degree `n` are the cochains of degree `n`
from `L` to `M`. -/
private def sheafHomTermGlobalSectionsEquiv (n : ℤ) :
    (abelianGlobalSectionsFunctor X).obj ((SheafOfModules.toSheaf _).obj (sheafHomTerm X L M n)) ≃+
      Cochain L M n :=
  (globalSectionsPiEquiv _).trans <|
    AddEquiv.piCongrRight fun t : Triplet n ↦ internalHomGlobalSectionsEquiv (L.X t.p) (M.X t.q)

private theorem sheafHomTermSectionsEquiv_d {U : X.C} (n : ℤ)
    (s : (sheafHomTerm X L M n).val.obj (op U)) :
    sheafHomTermSectionsEquiv L M U (n + 1) ((sheafHomDifferential X L M n).val.app (op U) s) =
      δ n (n + 1) (sheafHomTermSectionsEquiv L M U n s) := by
  refine Cochain.ext _ _ fun p q h ↦ ?_
  let G := SheafOfModules.forget (ringSheaf X.O) ⋙ PresheafOfModules.evaluation _ (op U)
  have hd := ConcreteCategory.congr_hom
    (congrArg G.map (sheafHomDifferential_comp_proj X L M n ⟨p, q, h⟩)) s
  simp only [Functor.map_add, Units.smul_def, Functor.map_zsmul, Functor.map_comp] at hd
  rw [δ_v n (n + 1) rfl _ p q h (q - 1) (p + 1) rfl rfl, sheafHomTermSectionsEquiv_v,
    sheafHomTermSectionsEquiv_v, sheafHomTermSectionsEquiv_v, Units.smul_def]
  refine (congrArg (internalHomSectionsEquiv _ _ U) hd).trans ((map_add _ _ _).trans ?_)
  exact congrArg _ (map_zsmul (internalHomSectionsEquiv _ _ U) _ _)

private theorem sheafHomTermGlobalSectionsEquiv_d (n : ℤ)
    (s : (abelianGlobalSectionsFunctor X).obj
      ((SheafOfModules.toSheaf _).obj (sheafHomTerm X L M n))) :
    sheafHomTermGlobalSectionsEquiv L M (n + 1) ((abelianGlobalSectionsFunctor X).map
        ((SheafOfModules.toSheaf _).map (sheafHomDifferential X L M n)) s) =
      δ n (n + 1) (sheafHomTermGlobalSectionsEquiv L M n s) := by
  refine Cochain.ext _ _ fun p q h ↦ ?_
  let G := SheafOfModules.toSheaf (ringSheaf X.O) ⋙ abelianGlobalSectionsFunctor X
  have hd := ConcreteCategory.congr_hom
    (congrArg G.map (sheafHomDifferential_comp_proj X L M n ⟨p, q, h⟩)) s
  simp only [Functor.map_add, Units.smul_def, Functor.map_zsmul, Functor.map_comp] at hd
  rw [δ_v n (n + 1) rfl _ p q h (q - 1) (p + 1) rfl rfl, Units.smul_def]
  refine (congrArg (internalHomGlobalSectionsEquiv _ _) hd).trans ((map_add _ _ _).trans ?_)
  exact congrArg _ (map_zsmul (internalHomGlobalSectionsEquiv _ _) _ _)

private theorem sheafHomTermSectionsEquiv_restrict {U V W : X.C} (f : V ⟶ U) (n p q : ℤ)
    (h : p + n = q) (s : (sheafHomTerm X L M n).val.obj (op U)) (g : W ⟶ V)
    (x : (L.X p).val.obj (op W)) :
    ((sheafHomTermSectionsEquiv L M U n s).v p q h).val.app (op (Over.mk (g ≫ f))) x =
      ((sheafHomTermSectionsEquiv L M V n ((sheafHomTerm X L M n).val.map f.op s)).v
        p q h).val.app (op (Over.mk g)) x := by
  have hs := (sheafHomTermSectionsEquiv_v (U := V) L M
    ((sheafHomTerm X L M n).val.map f.op s) p q h).trans
    (congrArg (internalHomSectionsEquiv _ _ V)
      (PresheafOfModules.naturality_apply (sheafHomProj X L M ⟨p, q, h⟩).val f.op s))
  exact (congrArg (fun a : (L.X p).over U ⟶ (M.X q).over U ↦ a.val.app (op (Over.mk (g ≫ f))) x)
    (sheafHomTermSectionsEquiv_v L M s p q h)).trans
    (congrArg (fun a : (L.X p).over V ⟶ (M.X q).over V ↦ a.val.app (op (Over.mk g)) x) hs).symm

private theorem sheafHomTermSectionsEquiv_smul {U W : X.C} (r : (ringSheaf X.O).obj.obj (op U))
    (n p q : ℤ) (h : p + n = q) (s : (sheafHomTerm X L M n).val.obj (op U)) (f : W ⟶ U)
    (x : (L.X p).val.obj (op W)) :
    ((sheafHomTermSectionsEquiv L M U n (r • s)).v p q h).val.app (op (Over.mk f)) x =
      (ringSheaf X.O).obj.map f.op r • (show (M.X q).val.obj (op W) from
        ((sheafHomTermSectionsEquiv L M U n s).v p q h).val.app (op (Over.mk f)) x) := by
  rw [sheafHomTermSectionsEquiv_v, sheafHomTermSectionsEquiv_v]
  exact congrArg (fun t ↦ (internalHomSectionsEquiv _ _ U t).val.app (op (Over.mk f)) x)
    (map_smul ((sheafHomProj X L M ⟨p, q, h⟩).val.app (op U)).hom r s)

private theorem sheafHomComplexObj_d (n : ℤ) :
    (sheafHomComplexObj X L M).d n (n + 1) = sheafHomDifferential X L M n :=
  CochainComplex.of_d _ _ _

/-- The sections over `U` of the internal Hom complex are the Hom complex of `L|_U` and `M|_U`. -/
private def sheafHomComplexObjSectionsIso (U : X.C) :
    sectionComplex X (sheafHomComplexObj X L M) U ≅
      (restrictComplex X L U).HomComplex (restrictComplex X M U) :=
  HomologicalComplex.Hom.isoOfComponents
    (fun n ↦ (sheafHomTermSectionsEquiv L M U n).toAddCommGrpIso) <| by
      rintro n _ rfl
      exact AddCommGrpCat.hom_ext <| AddMonoidHom.ext fun s ↦
        ((congrArg (fun f ↦ sheafHomTermSectionsEquiv L M U (n + 1) (f.val.app (op U) s))
          (sheafHomComplexObj_d L M n)).trans (sheafHomTermSectionsEquiv_d L M n s)).symm

/-- The global sections of the internal Hom complex are the Hom complex of `L` and `M`. -/
private def sheafHomComplexObjGlobalSectionsIso :
    globalSectionsComplex X (sheafHomComplexObj X L M) ≅
      (AddCommGrpCat.uliftFunctor.{v}.mapHomologicalComplex (ComplexShape.up ℤ)).obj
        (L.HomComplex M) :=
  HomologicalComplex.Hom.isoOfComponents
    (fun n ↦ ((sheafHomTermGlobalSectionsEquiv L M n).trans AddEquiv.ulift.symm).toAddCommGrpIso) <|
    by
      rintro n _ rfl
      exact AddCommGrpCat.hom_ext <| AddMonoidHom.ext fun s ↦ ULift.ext <|
        ((congrArg (fun f ↦ sheafHomTermGlobalSectionsEquiv L M (n + 1)
          ((abelianGlobalSectionsFunctor X).map ((SheafOfModules.toSheaf _).map f) s))
          (sheafHomComplexObj_d L M n)).trans (sheafHomTermGlobalSectionsEquiv_d L M n s)).symm

end Sections

/-! ### The internal Hom complex -/

/-- An internal Hom complex of `L` and `M`: a complex of `O`-modules with isomorphisms from its
sections over the objects to the Hom complexes of the restrictions of `L` and `M`, compatible with
restriction and `O`-linear, and from its global sections to the Hom complex of `L` and `M`. -/
structure SheafHomComplex (X : RingedSite.{u, v, w})
    (L M : CochainComplex (SheafOfModules.{m} (ringSheaf X.O)) ℤ) where
  /-- The complex of `O`-modules. -/
  obj : CochainComplex (SheafOfModules.{max u v m} (ringSheaf X.O)) ℤ
  /-- The sections over `U` are the Hom complex of the restrictions to `U`. -/
  sectionsIso : ∀ U : X.C,
    sectionComplex X obj U ≅ (restrictComplex X L U).HomComplex (restrictComplex X M U)
  /-- The identifications of the sections are compatible with restriction. -/
  restrict_natural : ∀ {U V : X.C} (f : V ⟶ U) (n p q : ℤ)
      (hpq : p + n = q) (s : (obj.X n).val.obj (op U))
      {W : X.C} (g : W ⟶ V) (x : (L.X p).val.obj (op W)),
    (((AddCommGrpCat.Hom.hom ((sectionsIso U).hom.f n) s).v p q hpq).val.app
        (op (Over.mk (g ≫ f))) x) =
      (((AddCommGrpCat.Hom.hom ((sectionsIso V).hom.f n)
        ((obj.X n).val.map f.op s)).v p q hpq).val.app (op (Over.mk g)) x)
  /-- The identifications of the sections are `O`-linear. -/
  smul_natural : ∀ (U : X.C) (r : (ringSheaf X.O).obj.obj (op U))
      (n p q : ℤ) (hpq : p + n = q) (s : (obj.X n).val.obj (op U))
      {W : X.C} (f : W ⟶ U) (x : (L.X p).val.obj (op W)),
    (((AddCommGrpCat.Hom.hom ((sectionsIso U).hom.f n) (r • s)).v p q hpq).val.app
        (op (Over.mk f))) x =
      ((ringSheaf X.O).obj.map f.op r) •
        (show (M.X q).val.obj (op W) from
          (((AddCommGrpCat.Hom.hom ((sectionsIso U).hom.f n) s).v p q hpq).val.app
            (op (Over.mk f))) x)
  /-- The global sections are the Hom complex of `L` and `M`. -/
  globalSectionsIso : globalSectionsComplex X obj ≅
    (AddCommGrpCat.uliftFunctor.{v}.mapHomologicalComplex (ComplexShape.up ℤ)).obj
      (L.HomComplex M)

variable (L M : CochainComplex (SheafOfModules.{m} (ringSheaf X.O)) ℤ)

/-- The internal Hom complex `SheafHom(L, M)`: its term of degree `n` is the product of the
`SheafHom(L^p, M^q)` over the pairs with `p + n = q`, and its differential is
`d(f) = d_M ∘ f - (-1)^n f ∘ d_L`. -/
@[stacks 0A8X, no_expose]
def sheafHomComplex : SheafHomComplex X L M where
  obj := sheafHomComplexObj X L M
  sectionsIso U := sheafHomComplexObjSectionsIso L M U
  restrict_natural f n p q h s _ g x := sheafHomTermSectionsEquiv_restrict L M f n p q h s g x
  smul_natural _ r n p q h s _ f x := sheafHomTermSectionsEquiv_smul L M r n p q h s f x
  globalSectionsIso := sheafHomComplexObjGlobalSectionsIso L M

/-- Let `s` be a global section of `SheafHom(L, M)`. The cochain `L ⟶ M` of `s` has over `U` the
value at the identity of `U` of the cochain `L|_U ⟶ M|_U` of the section of `s` over `U`. -/
theorem sheafHomComplex_globalSectionsIso_v_app (n p q : ℤ) (hpq : p + n = q)
    (s : (globalSectionsComplex X (sheafHomComplex X L M).obj).X n) (U : X.C)
    (x : (L.X p).val.obj (op U)) :
    (((AddCommGrpCat.Hom.hom ((sheafHomComplex X L M).globalSectionsIso.hom.f n) s).down.v
        p q hpq).val.app (op U)) x =
      (((AddCommGrpCat.Hom.hom (((sheafHomComplex X L M).sectionsIso U).hom.f n)
          (s.val (op U))).v p q hpq).val.app (op (Over.mk (𝟙 U)))) x :=
  congrArg (fun f : (L.X p).over U ⟶ (M.X q).over U ↦ f.val.app (op (Over.mk (𝟙 U))) x)
    (sheafHomTermSectionsEquiv_v L M (s.val (op U)) p q hpq).symm

/-- The cohomology of degree `n` of the global sections of `SheafHom(L, M)` is the group of
morphisms `L ⟶ M[n]` in the homotopy category `K(O)`. -/
@[stacks 0A8Z]
def sheafHomComplexHomologyEquivHomotopyCategory (n : ℤ) :
    (globalSectionsComplex X (sheafHomComplex X L M).obj).homology n ≃+
      ((HomotopyCategory.quotient (SheafOfModules.{m} (ringSheaf X.O)) (ComplexShape.up ℤ)).obj L ⟶
        (HomotopyCategory.quotient (SheafOfModules.{m} (ringSheaf X.O))
          (ComplexShape.up ℤ)).obj (M⟦n⟧)) :=
  ((HomologicalComplex.homologyFunctor _ (ComplexShape.up ℤ) n).mapIso
      (sheafHomComplex X L M).globalSectionsIso ≪≫
    ((L.HomComplex M).sc n).mapHomologyIso
      AddCommGrpCat.uliftFunctor.{v}).addCommGroupIsoToAddEquiv.trans <|
    AddEquiv.ulift.trans <| (homologyAddEquiv L M n).trans CohomologyClass.homAddEquiv

/-- The cohomology of degree `n` of the sections of `SheafHom(L, M)` over `U` is the group of
morphisms `L|_U ⟶ M|_U[n]` in the homotopy category `K(O|_U)`. -/
@[stacks 0A8Y]
def sheafHomComplexSectionHomologyEquivHomotopyCategory (X : RingedSite.{u, u, u})
    (L M : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ) (U : X.C) (n : ℤ) :
    (sectionComplex X (sheafHomComplex X L M).obj U).homology n ≃+
      ((HomotopyCategory.quotient (SheafOfModules.{u} ((ringSheaf X.O).over U))
          (ComplexShape.up ℤ)).obj (restrictComplex X L U) ⟶
        (HomotopyCategory.quotient (SheafOfModules.{u} ((ringSheaf X.O).over U))
          (ComplexShape.up ℤ)).obj ((restrictComplex X M U)⟦n⟧)) :=
  ((HomologicalComplex.homologyFunctor _ (ComplexShape.up ℤ) n).mapIso
      ((sheafHomComplex X L M).sectionsIso U)).addCommGroupIsoToAddEquiv.trans <|
    (homologyAddEquiv (restrictComplex X L U) (restrictComplex X M U) n).trans
      CohomologyClass.homAddEquiv

end AlgebraicGeometry.RingedSite

end

/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/HomComplex/RHom/ChangeOfRingsModelIsoRestrictedEvaluation.lean
StacksFrontier/Homology/HomComplex/RHom/RestrictScalarsLaxTensorAssoc.lean
StacksFrontier/Homology/HomComplex/RHom/RestrictScalarsLaxTensorProjection.lean
StacksFrontier/Homology/HomComplex/RHom/RestrictScalarsLaxTensorProjectionLeft.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import Preliminaries.MoreOnAlgebra.TensorComplex.Monoidal
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRingsExact
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.Algebra.Homology.Additive
public import Preliminaries.DerivedCategories.DerivedCategory.KInjective.AdjointAndProducts
public import Preliminaries.MoreOnAlgebra.ExtendScalars.Monoidal
public import Preliminaries.MoreOnAlgebra.KFlat.ScalarBaseChange

/-!
# Restriction of scalars of complexes is lax monoidal

For a homomorphism `f : R →+* S` of commutative rings: the map `X|_R ⊗ Y|_R ⟶ (X ⊗ Y)|_R` of
complexes of `R`-modules, and the projection formula.  Maps out of a tensor product of complexes are
compared on the elements `x ⊗ y`.

## Main definitions

* `CochainComplex.ExtendScalars.restrictScalarsLaxTensor`: `X|_R ⊗ Y|_R ⟶ (X ⊗ Y)|_R`.
* `CochainComplex.ExtendScalars.leftProjectionMap`: `K ⊗ L|_R ⟶ ((S ⊗ K) ⊗ L)|_R`.

## Main results

* `CochainComplex.ExtendScalars.restrictScalarsLaxTensor_associativity`: the associativity.
* `CochainComplex.ExtendScalars.isIso_leftProjectionMap`: the projection formula.
* `CochainComplex.ExtendScalars.leftProjectionMap_tensor`: the projection formula for `E ⊗ P`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory HomologicalComplex
open scoped TensorProduct ChangeOfRings

universe u

namespace CochainComplex.ExtendScalars

section Tensor

variable {R : Type u} [CommRing R] {K K' L L' M N : CochainComplex (ModuleCat.{u} R) ℤ}

/-- Two maps out of `K ⊗ L` are equal if they agree on the elements `x ⊗ y`. -/
theorem tensor_hom_ext {f g : K ⊗ L ⟶ N}
    (h : ∀ (p q n : ℤ) (hn : p + q = n) (x : K.X p) (y : L.X q),
      f.f n (ιTensorObj K L p q n hn (x ⊗ₜ[R] y)) = g.f n (ιTensorObj K L p q n hn (x ⊗ₜ[R] y))) :
    f = g :=
  HomologicalComplex.hom_ext _ _ fun n ↦ mapBifunctor.hom_ext fun p q hn ↦
    ModuleCat.hom_ext <| TensorProduct.ext' fun x y ↦ h p q n hn x y

/-- Two maps out of `(K ⊗ L) ⊗ M` are equal if they agree on the elements `(x ⊗ y) ⊗ z`. -/
theorem tensor_hom_ext₃ {f g : (K ⊗ L) ⊗ M ⟶ N}
    (h : ∀ (p q r s n : ℤ) (hs : p + q = s) (hn : s + r = n) (x : K.X p) (y : L.X q) (z : M.X r),
      f.f n (ιTensorObj (K ⊗ L) M s r n hn
          ((ιTensorObj K L p q s hs (x ⊗ₜ[R] y) : (K ⊗ L).X s) ⊗ₜ[R] z)) =
        g.f n (ιTensorObj (K ⊗ L) M s r n hn
          ((ιTensorObj K L p q s hs (x ⊗ₜ[R] y) : (K ⊗ L).X s) ⊗ₜ[R] z))) :
    f = g := by
  refine tensor_hom_ext fun s r n hn w z ↦ ?_
  let a (f : (K ⊗ L) ⊗ M ⟶ N) : (K ⊗ L).X s ⟶ N.X n := ModuleCat.ofHom
    ((f.f n).hom ∘ₗ (ιTensorObj (K ⊗ L) M s r n hn).hom ∘ₗ
      (TensorProduct.mk R ((K ⊗ L).X s) (M.X r)).flip z)
  exact congr($(show a f = a g from mapBifunctor.hom_ext fun p q hs ↦
    ModuleCat.hom_ext <| TensorProduct.ext' fun x y ↦ h p q r s n hs hn x y z).hom w)

/-- A tensor product of maps of complexes on the element `x ⊗ y`. -/
theorem tensorHom_f_ιTensorObj (f : K ⟶ K') (g : L ⟶ L') {p q n : ℤ} (hn : p + q = n) (x : K.X p)
    (y : L.X q) :
    (f ⊗ₘ g).f n (ιTensorObj K L p q n hn (x ⊗ₜ[R] y)) =
      ιTensorObj K' L' p q n hn (f.f p x ⊗ₜ[R] g.f q y) :=
  congr($(ι_mapBifunctorMap f g (curriedTensor (ModuleCat.{u} R)) (.up ℤ) p q n hn).hom (x ⊗ₜ[R] y))

/-- The associator sends `(x ⊗ y) ⊗ z` to `x ⊗ (y ⊗ z)`. -/
theorem associator_hom_f_ιTensorObj_tmul {p q r s t n : ℤ} (hs : p + q = s) (ht : q + r = t)
    (hn : s + r = n) (hn' : p + t = n) (x : K.X p) (y : L.X q) (z : M.X r) :
    (α_ K L M).hom.f n (ιTensorObj (K ⊗ L) M s r n hn
        ((ιTensorObj K L p q s hs (x ⊗ₜ[R] y) : (K ⊗ L).X s) ⊗ₜ[R] z)) =
      ιTensorObj K (L ⊗ M) p t n hn'
        (x ⊗ₜ[R] (ιTensorObj L M q r t ht (y ⊗ₜ[R] z) : (L ⊗ M).X t)) := by
  subst hs ht
  exact congr($(ιTensorObj_associator_hom K L M p q r n hn) ((x ⊗ₜ[R] y) ⊗ₜ[R] z))

end Tensor

variable {R S : Type u} [CommRing R] [CommRing S] (f : R →+* S)

local instance : (ModuleCat.extendScalars.{u, u, u} f).Additive :=
  (ModuleCat.extendRestrictScalarsAdj.{u, u, u} f).left_adjoint_additive

/-- Extension and restriction of scalars as an adjunction between complexes of modules.  An
abbreviation, since its two functors are the ones of `Adjunction.mapHomologicalComplex`. -/
abbrev extendRestrictScalarsComplexAdj :
    mapCochainComplex f ⊣ CochainComplex.restrictScalarsLarge.{u, u, u} f :=
  (ModuleCat.extendRestrictScalarsAdj.{u, u, u} f).mapHomologicalComplex (ComplexShape.up ℤ)

/-- The transpose of `g : S ⊗ K ⟶ X` sends `x` to `g (1 ⊗ x)`. -/
theorem homEquiv_f_apply {K : CochainComplex (ModuleCat.{u} R) ℤ}
    {X : CochainComplex (ModuleCat.{u} S) ℤ} (g : (mapCochainComplex f).obj K ⟶ X) (n : ℤ)
    (x : K.X n) :
    ((extendRestrictScalarsComplexAdj f).homEquiv K X g).f n x = g.f n ((1 : S) ⊗ₜ[R,f] x) := by
  rw [Adjunction.homEquiv_unit]
  exact congrArg (g.f n) (ModuleCat.extendRestrictScalarsAdj_unit_app_apply f (K.X n) x)

/-- The counit of extension and restriction of scalars sends `1 ⊗ x` to `x`. -/
theorem counit_app_f_one_tmul (X : CochainComplex (ModuleCat.{u} S) ℤ) (n : ℤ) (x : X.X n) :
    ((extendRestrictScalarsComplexAdj f).counit.app X).f n ((1 : S) ⊗ₜ[R,f] x) = x :=
  ModuleCat.extendRestrictScalarsAdj_counit_app_apply_one_tmul f (X.X n) x

/-- The inverse of the monoidality isomorphism sends `1 ⊗ (x ⊗ y)` to `(1 ⊗ x) ⊗ (1 ⊗ y)`. -/
theorem extendScalarsMonoidalIso_inv_f_one_tmul (K L : CochainComplex (ModuleCat.{u} R) ℤ)
    {p q n : ℤ} (hn : p + q = n) (x : K.X p) (y : L.X q) :
    (extendScalarsMonoidalIso f K L).inv.f n ((1 : S) ⊗ₜ[R,f] ιTensorObj K L p q n hn (x ⊗ₜ[R] y)) =
      ιTensorObj ((mapCochainComplex f).obj K) ((mapCochainComplex f).obj L) p q n hn
        (((1 : S) ⊗ₜ[R,f] x) ⊗ₜ[S] ((1 : S) ⊗ₜ[R,f] y)) := by
  have h : ((extendScalarsMonoidalIso f K L).hom.f n) (ιTensorObj ((mapCochainComplex f).obj K)
      ((mapCochainComplex f).obj L) p q n hn (((1 : S) ⊗ₜ[R,f] x) ⊗ₜ[S] ((1 : S) ⊗ₜ[R,f] y))) =
      (1 : S) ⊗ₜ[R,f] ιTensorObj K L p q n hn (x ⊗ₜ[R] y) := by
    refine congr($(ι_extendScalarsMonoidalIso_hom f K L n p q hn)
      (((1 : S) ⊗ₜ[R,f] x) ⊗ₜ[S] ((1 : S) ⊗ₜ[R,f] y))).trans ?_
    refine (ConcreteCategory.comp_apply _ _ _).trans <|
      congrArg ((ModuleCat.extendScalars.{u, u, u} f).map (ιTensorObj K L p q n hn))
        (?_ : _ = (1 : S) ⊗ₜ[R,f] (x ⊗ₜ[R] y))
    refine congrArg (Functor.LaxMonoidal.μ (ModuleCat.extendScalars.{u, u, u} f) (K.X p)
      (L.X q)).hom (ModuleCat.extendScalars_δ_tmul f (K.X p) (L.X q) x y).symm |>.trans ?_
    exact congr($(Functor.Monoidal.δ_μ (ModuleCat.extendScalars.{u, u, u} f) (K.X p) (L.X q)) _)
  exact (congrArg ((extendScalarsMonoidalIso f K L).inv.f n) h).symm.trans
    congr($(congr_hom (extendScalarsMonoidalIso f K L).hom_inv_id n) _)

/-- Two maps out of an extension of scalars are equal if they agree on the elements `1 ⊗ x`. -/
theorem extendScalars_hom_ext {K : CochainComplex (ModuleCat.{u} R) ℤ}
    {X : CochainComplex (ModuleCat.{u} S) ℤ} {g h : (mapCochainComplex f).obj K ⟶ X}
    (H : ∀ (n : ℤ) (x : K.X n), g.f n ((1 : S) ⊗ₜ[R,f] x) = h.f n ((1 : S) ⊗ₜ[R,f] x)) : g = h :=
  ((extendRestrictScalarsComplexAdj f).homEquiv K X).injective <|
    HomologicalComplex.hom_ext _ _ fun n ↦ ModuleCat.hom_ext <| LinearMap.ext fun x ↦
      (homEquiv_f_apply f g n x).trans ((H n x).trans (homEquiv_f_apply f h n x).symm)

/-- The inverse of the monoidality isomorphism is natural. -/
theorem extendScalarsMonoidalIso_inv_naturality
    {K K' L L' : CochainComplex (ModuleCat.{u} R) ℤ} (a : K ⟶ K') (b : L ⟶ L') :
    (mapCochainComplex f).map (a ⊗ₘ b) ≫ (extendScalarsMonoidalIso f K' L').inv =
      (extendScalarsMonoidalIso f K L).inv ≫
        ((mapCochainComplex f).map a ⊗ₘ (mapCochainComplex f).map b) := by
  rw [Iso.comp_inv_eq, Category.assoc, extendScalarsMonoidalIso_naturality, Iso.inv_hom_id_assoc]

/-- The lax monoidal structure map `X|_R ⊗ Y|_R ⟶ (X ⊗ Y)|_R` of restriction of scalars on
complexes: the transpose of `S ⊗ (X|_R ⊗ Y|_R) ≅ (S ⊗ X|_R) ⊗ (S ⊗ Y|_R) ⟶ X ⊗ Y`. -/
def restrictScalarsLaxTensor (X Y : CochainComplex (ModuleCat.{u} S) ℤ) :
    (CochainComplex.restrictScalarsLarge.{u, u, u} f).obj X ⊗
        (CochainComplex.restrictScalarsLarge.{u, u, u} f).obj Y ⟶
      (CochainComplex.restrictScalarsLarge.{u, u, u} f).obj (X ⊗ Y) :=
  (extendRestrictScalarsComplexAdj f).homEquiv _ _
    ((extendScalarsMonoidalIso f ((CochainComplex.restrictScalarsLarge.{u, u, u} f).obj X)
          ((CochainComplex.restrictScalarsLarge.{u, u, u} f).obj Y)).inv ≫
      ((extendRestrictScalarsComplexAdj f).counit.app X ⊗ₘ
        (extendRestrictScalarsComplexAdj f).counit.app Y))

/-- The lax monoidal structure map sends `x ⊗ y` to `x ⊗ y`. -/
theorem restrictScalarsLaxTensor_f_ιTensorObj (X Y : CochainComplex (ModuleCat.{u} S) ℤ)
    {p q n : ℤ} (hn : p + q = n)
    (x : ((CochainComplex.restrictScalarsLarge.{u, u, u} f).obj X).X p)
    (y : ((CochainComplex.restrictScalarsLarge.{u, u, u} f).obj Y).X q) :
    (restrictScalarsLaxTensor f X Y).f n (ιTensorObj
        ((CochainComplex.restrictScalarsLarge.{u, u, u} f).obj X)
        ((CochainComplex.restrictScalarsLarge.{u, u, u} f).obj Y) p q n hn (x ⊗ₜ[R] y)) =
      ιTensorObj X Y p q n hn ((x : X.X p) ⊗ₜ[S] (y : Y.X q)) := by
  let ε := (extendRestrictScalarsComplexAdj f).counit
  rw [restrictScalarsLaxTensor, homEquiv_f_apply]
  refine (congrArg ((ε.app X ⊗ₘ ε.app Y).f n)
    (extendScalarsMonoidalIso_inv_f_one_tmul f _ _ hn x y)).trans ?_
  refine (tensorHom_f_ιTensorObj _ _ hn _ _).trans ?_
  exact congr((ιTensorObj X Y p q n hn).hom ($(counit_app_f_one_tmul f X p x) ⊗ₜ[S]
    $(counit_app_f_one_tmul f Y q y)))

/-- The lax monoidal structure map of restriction of scalars is natural. -/
theorem restrictScalarsLaxTensor_naturality
    {X X' Y Y' : CochainComplex (ModuleCat.{u} S) ℤ} (a : X ⟶ X') (b : Y ⟶ Y') :
    ((CochainComplex.restrictScalarsLarge.{u, u, u} f).map a ⊗ₘ
          (CochainComplex.restrictScalarsLarge.{u, u, u} f).map b) ≫
        restrictScalarsLaxTensor f X' Y' =
      restrictScalarsLaxTensor f X Y ≫
        (CochainComplex.restrictScalarsLarge.{u, u, u} f).map (a ⊗ₘ b) :=
  tensor_hom_ext fun p q n hn x y ↦
    (congrArg ((restrictScalarsLaxTensor f X' Y').f n) (tensorHom_f_ιTensorObj _ _ hn x y)).trans <|
      (restrictScalarsLaxTensor_f_ιTensorObj f X' Y' hn _ _).trans <|
        (tensorHom_f_ιTensorObj a b hn (x : X.X p) (y : Y.X q)).symm.trans
          (congrArg ((a ⊗ₘ b).f n) (restrictScalarsLaxTensor_f_ιTensorObj f X Y hn x y)).symm

/-- The lax monoidal structure map of restriction of scalars is associative. -/
theorem restrictScalarsLaxTensor_associativity
    (X Y Z : CochainComplex (ModuleCat.{u} S) ℤ) :
    (restrictScalarsLaxTensor f X Y ⊗ₘ
          𝟙 ((CochainComplex.restrictScalarsLarge.{u, u, u} f).obj Z)) ≫
        restrictScalarsLaxTensor f (X ⊗ Y) Z ≫
          (CochainComplex.restrictScalarsLarge.{u, u, u} f).map (α_ X Y Z).hom =
      (α_ ((CochainComplex.restrictScalarsLarge.{u, u, u} f).obj X)
            ((CochainComplex.restrictScalarsLarge.{u, u, u} f).obj Y)
            ((CochainComplex.restrictScalarsLarge.{u, u, u} f).obj Z)).hom ≫
        (𝟙 ((CochainComplex.restrictScalarsLarge.{u, u, u} f).obj X) ⊗ₘ
            restrictScalarsLaxTensor f Y Z) ≫
          restrictScalarsLaxTensor f X (Y ⊗ Z) := by
  let ρ := restrictScalarsLaxTensor f
  let res := (CochainComplex.restrictScalarsLarge.{u, u, u} f).obj
  refine tensor_hom_ext₃ fun p q r s n hs hn x y z ↦ ?_
  have hn' : p + (q + r) = n := by lia
  have h₁ := (congrArg ((ρ (X ⊗ Y) Z).f n) (tensorHom_f_ιTensorObj (ρ X Y) (𝟙 _) hn
      (ιTensorObj (res X) (res Y) p q s hs (x ⊗ₜ[R] y)) z)).trans
    ((restrictScalarsLaxTensor_f_ιTensorObj f (X ⊗ Y) Z hn _ z).trans
      congr((ιTensorObj (X ⊗ Y) Z s r n hn).hom
        ($(restrictScalarsLaxTensor_f_ιTensorObj f X Y hs x y) ⊗ₜ[S] (z : Z.X r))))
  have h₂ := (congrArg ((ρ X (Y ⊗ Z)).f n) (tensorHom_f_ιTensorObj (𝟙 _) (ρ Y Z) hn' x
      (ιTensorObj (res Y) (res Z) q r _ rfl (y ⊗ₜ[R] z)))).trans
    ((restrictScalarsLaxTensor_f_ιTensorObj f X (Y ⊗ Z) hn' x _).trans
      congr((ιTensorObj X (Y ⊗ Z) p (q + r) n hn').hom
        ((x : X.X p) ⊗ₜ[S] $(restrictScalarsLaxTensor_f_ιTensorObj f Y Z rfl y z))))
  refine (congrArg ((α_ X Y Z).hom.f n) h₁).trans <|
    (associator_hom_f_ιTensorObj_tmul (K := X) (L := Y) (M := Z) hs rfl hn hn' _ _ _).trans <|
      h₂.symm.trans ?_
  exact (congrArg ((ρ X (Y ⊗ Z)).f n) (congrArg ((𝟙 _ ⊗ₘ ρ Y Z).f n)
    (associator_hom_f_ιTensorObj_tmul (K := res X) (L := res Y) (M := res Z)
      hs rfl hn hn' x y z))).symm

/-- The unit of extension and restriction of scalars is monoidal. -/
theorem unit_tensorHom_comp_restrictScalarsLaxTensor (K L : CochainComplex (ModuleCat.{u} R) ℤ) :
    ((extendRestrictScalarsComplexAdj f).unit.app K ⊗ₘ
          (extendRestrictScalarsComplexAdj f).unit.app L) ≫
        restrictScalarsLaxTensor f ((mapCochainComplex f).obj K) ((mapCochainComplex f).obj L) =
      (extendRestrictScalarsComplexAdj f).unit.app (K ⊗ L) ≫
        (CochainComplex.restrictScalarsLarge.{u, u, u} f).map
          (extendScalarsMonoidalIso f K L).inv := by
  let η := (extendRestrictScalarsComplexAdj f).unit
  let ext := (mapCochainComplex f).obj
  refine tensor_hom_ext fun p q n hn x y ↦ ?_
  refine (congrArg ((restrictScalarsLaxTensor f (ext K) (ext L)).f n)
    (tensorHom_f_ιTensorObj (η.app K) (η.app L) hn x y)).trans ?_
  exact (restrictScalarsLaxTensor_f_ιTensorObj f (ext K) (ext L) hn _ _).trans
    (extendScalarsMonoidalIso_inv_f_one_tmul f K L hn x y).symm

/-! ### The projection formula -/

section Projection

variable (K : CochainComplex (ModuleCat.{u} R) ℤ) (L : CochainComplex (ModuleCat.{u} S) ℤ)

/-- The inverse of the projection formula `(L ⊗ (S ⊗ K))|_R ≅ L|_R ⊗ K` is the transpose of
`S ⊗ (L|_R ⊗ K) ≅ (S ⊗ L|_R) ⊗ (S ⊗ K) ⟶ L ⊗ (S ⊗ K)`. -/
theorem baseChange_tensor_iso_inv_eq_homEquiv :
    (CochainComplex.KFlat.ScalarBaseChange.baseChangeTensorIso.{u, u, u} f K L).inv =
    (extendRestrictScalarsComplexAdj f).homEquiv _ _
      ((extendScalarsMonoidalIso f
            ((CochainComplex.restrictScalarsLarge.{u, u, u} f).obj L) K).inv ≫
        ((extendRestrictScalarsComplexAdj f).counit.app L ⊗ₘ
          𝟙 ((mapCochainComplex f).obj K))) := by
  refine tensor_hom_ext fun p q n hn y x ↦ ?_
  let ε := (extendRestrictScalarsComplexAdj f).counit
  let ext := (mapCochainComplex f).obj
  refine Eq.trans ?_ (homEquiv_f_apply f (X := L ⊗ ext K) _ n _).symm
  refine congr($(CochainComplex.KFlat.ScalarBaseChange.baseChangeTensorIsoX_inv_ι f K L n p q hn)
    (y ⊗ₜ[R] x)).trans (Eq.symm ?_)
  refine (congrArg ((ε.app L ⊗ₘ 𝟙 (ext K)).f n)
    (extendScalarsMonoidalIso_inv_f_one_tmul f _ _ hn y x)).trans ?_
  refine (tensorHom_f_ιTensorObj _ _ hn _ _).trans ?_
  exact congr((ιTensorObj L ((mapCochainComplex f).obj K) p q n hn).hom
    ($(counit_app_f_one_tmul f L p y) ⊗ₜ[S] ((1 : S) ⊗ₜ[R,f] x)))

/-- The inverse of the projection formula `(L ⊗ (S ⊗ K))|_R ≅ L|_R ⊗ K` is the lax monoidal
structure map after the unit. -/
theorem baseChange_tensor_iso_inv_eq :
    (CochainComplex.KFlat.ScalarBaseChange.baseChangeTensorIso.{u, u, u} f K L).inv =
      (𝟙 ((CochainComplex.restrictScalarsLarge.{u, u, u} f).obj L) ⊗ₘ
          (extendRestrictScalarsComplexAdj f).unit.app K) ≫
        restrictScalarsLaxTensor f L ((mapCochainComplex f).obj K) := by
  refine tensor_hom_ext fun p q n hn y x ↦ ?_
  refine congr($(CochainComplex.KFlat.ScalarBaseChange.baseChangeTensorIsoX_inv_ι f K L n p q hn)
    (y ⊗ₜ[R] x)).trans (Eq.symm ?_)
  let ext := (mapCochainComplex f).obj
  exact (congrArg ((restrictScalarsLaxTensor f L (ext K)).f n)
    (tensorHom_f_ιTensorObj (𝟙 _) ((extendRestrictScalarsComplexAdj f).unit.app K) hn y x)).trans
      (restrictScalarsLaxTensor_f_ιTensorObj f L (ext K) hn _ _)

/-- The map `W ⊗ V|_R ⟶ ((S ⊗ W) ⊗ V)|_R` of modules, `w ⊗ v ↦ (1 ⊗ w) ⊗ v`. -/
def leftProjectionModuleMap (W : ModuleCat.{u} R) (V : ModuleCat.{u} S) :
    W ⊗ (ModuleCat.restrictScalars.{u} f).obj V ⟶
      (ModuleCat.restrictScalars.{u} f).obj ((ModuleCat.extendScalars.{u, u, u} f).obj W ⊗ V) :=
  (β_ _ _).hom ≫ (CochainComplex.KFlat.ScalarBaseChange.projectionFormulaIso.{u, u, u} f V W).inv ≫
    (ModuleCat.restrictScalars.{u} f).map (β_ _ _).hom

/-- `leftProjectionModuleMap` sends `w ⊗ v` to `(1 ⊗ w) ⊗ v`. -/
theorem leftProjectionModuleMap_tmul (W : ModuleCat.{u} R) (V : ModuleCat.{u} S) (w : W)
    (v : V) :
    (leftProjectionModuleMap f W V).hom (w ⊗ₜ[R] (v : (ModuleCat.restrictScalars.{u} f).obj V)) =
      TensorProduct.tmul S (M := (ModuleCat.extendScalars.{u, u, u} f).obj W) (N := V)
        ((1 : S) ⊗ₜ[R,f] w) v :=
  rfl

/-- `leftProjectionModuleMap` is an isomorphism. -/
instance isIso_leftProjectionModuleMap (W : ModuleCat.{u} R) (V : ModuleCat.{u} S) :
    IsIso (leftProjectionModuleMap f W V) := by
  unfold leftProjectionModuleMap
  infer_instance

/-- The projection map `K ⊗ L|_R ⟶ ((S ⊗ K) ⊗ L)|_R` with the extended factor on the left,
`x ⊗ y ↦ (1 ⊗ x) ⊗ y`. -/
def leftProjectionMap :
    K ⊗ (CochainComplex.restrictScalarsLarge.{u, u, u} f).obj L ⟶
      (CochainComplex.restrictScalarsLarge.{u, u, u} f).obj ((mapCochainComplex f).obj K ⊗ L) :=
  ((extendRestrictScalarsComplexAdj f).unit.app K ⊗ₘ
      𝟙 ((CochainComplex.restrictScalarsLarge.{u, u, u} f).obj L)) ≫
    restrictScalarsLaxTensor f ((mapCochainComplex f).obj K) L

/-- The projection map sends `x ⊗ y` to `(1 ⊗ x) ⊗ y`. -/
theorem leftProjectionMap_f_ιTensorObj {p q n : ℤ} (hn : p + q = n) (x : K.X p)
    (y : ((CochainComplex.restrictScalarsLarge.{u, u, u} f).obj L).X q) :
    (leftProjectionMap f K L).f n (ιTensorObj K
        ((CochainComplex.restrictScalarsLarge.{u, u, u} f).obj L) p q n hn (x ⊗ₜ[R] y)) =
      ιTensorObj ((mapCochainComplex f).obj K) L p q n hn
        (((1 : S) ⊗ₜ[R,f] x) ⊗ₜ[S] (y : L.X q)) :=
  (congrArg ((restrictScalarsLaxTensor f ((mapCochainComplex f).obj K) L).f n)
    (tensorHom_f_ιTensorObj ((extendRestrictScalarsComplexAdj f).unit.app K) (𝟙 _) hn x y)).trans
      (restrictScalarsLaxTensor_f_ιTensorObj f ((mapCochainComplex f).obj K) L hn _ _)

/-- The projection map on a summand of the total complex. -/
theorem ιTensorObj_leftProjectionMap_f (a b n : ℤ) (h : a + b = n) :
    HomologicalComplex.ιTensorObj K ((CochainComplex.restrictScalarsLarge.{u, u, u} f).obj L)
        a b n h ≫ (leftProjectionMap f K L).f n =
      leftProjectionModuleMap f (K.X a) (L.X b) ≫
        (ModuleCat.restrictScalars.{u} f).map
          (HomologicalComplex.ιTensorObj ((mapCochainComplex f).obj K) L a b n h) :=
  ModuleCat.hom_ext <| TensorProduct.ext' fun x y ↦ leftProjectionMap_f_ιTensorObj f K L h x y

/-- The projection map is an isomorphism. -/
instance isIso_leftProjectionMap : IsIso (leftProjectionMap f K L) := by
  suffices ∀ n, IsIso ((leftProjectionMap f K L).f n) from
    HomologicalComplex.Hom.isIso_of_components _
  intro n
  let RL := (CochainComplex.restrictScalarsLarge.{u, u, u} f).obj L
  let p : ℤ × ℤ → ℤ := fun x ↦ x.1 + x.2
  let Z₁ := ((GradedObject.mapBifunctor (curriedTensor (ModuleCat.{u} R)) ℤ ℤ).obj K.X).obj RL.X
  let Z₂ := ((GradedObject.mapBifunctor (curriedTensor (ModuleCat.{u} S)) ℤ ℤ).obj
    ((mapCochainComplex f).obj K).X).obj L.X
  have hc₁ := Z₁.isColimitCofanMapObj p n
  have hc₂ := isColimitOfPreserves (ModuleCat.restrictScalars.{u} f) (Z₂.isColimitCofanMapObj p n)
  let w : Discrete.functor (Z₁.mapObjFun p n) ≅
      Discrete.functor (Z₂.mapObjFun p n) ⋙ ModuleCat.restrictScalars.{u} f :=
    Discrete.natIso fun ⟨⟨⟨a, b⟩, _⟩⟩ ↦
      @asIso _ _ _ _ (leftProjectionModuleMap f (K.X a) (L.X b))
        (isIso_leftProjectionModuleMap f (K.X a) (L.X b))
  have he : (leftProjectionMap f K L).f n = (hc₁.coconePointsIsoOfNatIso hc₂ w).hom := by
    refine hc₁.hom_ext fun ⟨⟨⟨a, b⟩, hab⟩⟩ ↦ ?_
    refine Eq.trans ?_ (IsColimit.comp_coconePointsIsoOfNatIso_hom hc₁ hc₂ w _).symm
    exact ιTensorObj_leftProjectionMap_f f K L a b n hab
  rw [he]
  exact (hc₁.coconePointsIsoOfNatIso hc₂ w).isIso_hom

/-- The projection map is natural in the complex of `S`-modules. -/
theorem leftProjectionMap_naturality_right {L L' : CochainComplex (ModuleCat.{u} S) ℤ}
    (v : L ⟶ L') :
    (K ◁ (CochainComplex.restrictScalarsLarge.{u, u, u} f).map v) ≫ leftProjectionMap f K L' =
      leftProjectionMap f K L ≫
        (CochainComplex.restrictScalarsLarge.{u, u, u} f).map
          ((mapCochainComplex f).obj K ◁ v) := by
  rw [← id_tensorHom, ← id_tensorHom]
  exact tensor_hom_ext fun p q n hn x y ↦
    (congrArg ((leftProjectionMap f K L').f n) (tensorHom_f_ιTensorObj (𝟙 K) _ hn x y)).trans <|
      (leftProjectionMap_f_ιTensorObj f K L' hn _ _).trans <|
        (tensorHom_f_ιTensorObj (𝟙 _) v hn _ (y : L.X q)).symm.trans
          (congrArg ((𝟙 _ ⊗ₘ v).f n) (leftProjectionMap_f_ιTensorObj f K L hn x y)).symm

/-- The projection map of `P`, tensored with `E`, followed by that of `E` sends `x ⊗ (y ⊗ z)` to
`(1 ⊗ x) ⊗ ((1 ⊗ y) ⊗ z)`. -/
private lemma tensorHom_comp_leftProjectionMap_f_ιTensorObj
    (E P : CochainComplex (ModuleCat.{u} R) ℤ) (Z : CochainComplex (ModuleCat.{u} S) ℤ)
    {p q r n : ℤ} (hn : p + (q + r) = n) (x : E.X p) (y : P.X q)
    (z : ((CochainComplex.restrictScalarsLarge.{u, u, u} f).obj Z).X r) :
    (leftProjectionMap f E ((mapCochainComplex f).obj P ⊗ Z)).f n
        ((𝟙 E ⊗ₘ leftProjectionMap f P Z).f n (ιTensorObj E _ p (q + r) n hn
          (x ⊗ₜ[R] (ιTensorObj P ((CochainComplex.restrictScalarsLarge.{u, u, u} f).obj Z) q r
            (q + r) rfl (y ⊗ₜ[R] z) : (P ⊗ _).X (q + r))))) =
      ιTensorObj ((mapCochainComplex f).obj E) ((mapCochainComplex f).obj P ⊗ Z) p (q + r) n hn
        (((1 : S) ⊗ₜ[R,f] x) ⊗ₜ[S]
          (ιTensorObj ((mapCochainComplex f).obj P) Z q r (q + r) rfl
            (((1 : S) ⊗ₜ[R,f] y) ⊗ₜ[S] (z : Z.X r)) :
              ((mapCochainComplex f).obj P ⊗ Z).X (q + r))) :=
  (congrArg ((leftProjectionMap f E ((mapCochainComplex f).obj P ⊗ Z)).f n)
    ((tensorHom_f_ιTensorObj (𝟙 E) (leftProjectionMap f P Z) hn x
      (ιTensorObj P ((CochainComplex.restrictScalarsLarge.{u, u, u} f).obj Z) q r _ rfl
        (y ⊗ₜ[R] z))).trans
      congr((ιTensorObj E _ p (q + r) n hn).hom
        (x ⊗ₜ[R] $(leftProjectionMap_f_ιTensorObj f P Z rfl y z))))).trans
    (leftProjectionMap_f_ιTensorObj f E ((mapCochainComplex f).obj P ⊗ Z) hn x
      (ιTensorObj ((mapCochainComplex f).obj P) Z q r (q + r) rfl
        (((1 : S) ⊗ₜ[R,f] y) ⊗ₜ[S] (z : Z.X r))))

/-- The projection map of `E ⊗ K` is the composite of those of `K` and of `E`. -/
theorem leftProjectionMap_tensor (E P : CochainComplex (ModuleCat.{u} R) ℤ)
    (Z : CochainComplex (ModuleCat.{u} S) ℤ) :
    leftProjectionMap f (E ⊗ P) Z ≫
        (CochainComplex.restrictScalarsLarge.{u, u, u} f).map
          ((extendScalarsMonoidalIso f E P).inv ▷ Z) =
      (α_ E P ((CochainComplex.restrictScalarsLarge.{u, u, u} f).obj Z)).hom ≫
        (E ◁ leftProjectionMap f P Z) ≫ leftProjectionMap f E ((mapCochainComplex f).obj P ⊗ Z) ≫
          (CochainComplex.restrictScalarsLarge.{u, u, u} f).map
            (α_ ((mapCochainComplex f).obj E) ((mapCochainComplex f).obj P) Z).inv := by
  let a := (CochainComplex.restrictScalarsLarge.{u, u, u} f).mapIso
    (α_ ((mapCochainComplex f).obj E) ((mapCochainComplex f).obj P) Z)
  rw [← tensorHom_id, ← id_tensorHom]
  suffices h : (leftProjectionMap f (E ⊗ P) Z ≫
      (CochainComplex.restrictScalarsLarge.{u, u, u} f).map
        ((extendScalarsMonoidalIso f E P).inv ⊗ₘ 𝟙 Z)) ≫ a.hom =
      (α_ _ _ _).hom ≫ (𝟙 E ⊗ₘ leftProjectionMap f P Z) ≫ leftProjectionMap f E _ from
    ((Iso.eq_comp_inv a).2 h).trans (by simp only [Category.assoc]; rfl)
  let ε := (mapCochainComplex f).obj
  let μ := (extendScalarsMonoidalIso f E P).inv
  refine tensor_hom_ext₃ fun p q r s n hs hn x y z ↦ ?_
  have hn' : p + (q + r) = n := by lia
  let e : (E ⊗ P).X s := ιTensorObj E P p q s hs (x ⊗ₜ[R] y)
  have h₁ : (μ ⊗ₘ 𝟙 Z).f n ((leftProjectionMap f (E ⊗ P) Z).f n
      (ιTensorObj _ ((CochainComplex.restrictScalarsLarge.{u, u, u} f).obj Z) s r n hn
        (e ⊗ₜ[R] z))) = _ :=
    (congrArg ((μ ⊗ₘ 𝟙 Z).f n) (leftProjectionMap_f_ιTensorObj f (E ⊗ P) Z hn e z)).trans <|
      (tensorHom_f_ιTensorObj μ (𝟙 Z) hn ((1 : S) ⊗ₜ[R,f] e) (z : Z.X r)).trans
        congr((ιTensorObj (ε E ⊗ ε P) Z s r n hn).hom
          ($(extendScalarsMonoidalIso_inv_f_one_tmul f E P hs x y) ⊗ₜ[S] (z : Z.X r)))
  have h₂ : (α_ (ε E) (ε P) Z).hom.f n _ = _ :=
    associator_hom_f_ιTensorObj_tmul (K := ε E) (L := ε P) (M := Z) hs rfl hn hn'
      ((1 : S) ⊗ₜ[R,f] x) ((1 : S) ⊗ₜ[R,f] y) z
  have h₃ := tensorHom_comp_leftProjectionMap_f_ιTensorObj f E P Z hn' x y z
  exact (congrArg ((α_ (ε E) (ε P) Z).hom.f n) h₁).trans <| h₂.trans <| h₃.symm.trans <|
    (congrArg (fun w ↦ (leftProjectionMap f E (ε P ⊗ Z)).f n
      ((𝟙 E ⊗ₘ leftProjectionMap f P Z).f n w)) (associator_hom_f_ιTensorObj_tmul (K := E) (L := P)
        (M := (CochainComplex.restrictScalarsLarge.{u, u, u} f).obj Z) hs rfl hn hn' x y z)).symm

end Projection

end CochainComplex.ExtendScalars

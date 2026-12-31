/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/TensorGlobalPresentation.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings.
-/
module

public import Preliminaries.Categories.Limits.ColimitComposition
public import Preliminaries.Categories.Pullback
public import Preliminaries.CommutativeAlgebra.FinitePresentation.ColimitsII.QuasiFiniteFactorization
public import Preliminaries.CommutativeAlgebra.Flat.FaithfullyFlatComp
public import Preliminaries.CommutativeAlgebra.QuasiFinite.Descent
public import Preliminaries.CommutativeAlgebra.Smooth.InfinitesimalLifting
public import Preliminaries.CommutativeAlgebra.Smooth.Syntomic
public import Preliminaries.CommutativeAlgebra.Unramified.Properties
public import Preliminaries.ModulesOnSites.Sheaf.GlobalPresentationOfPresentation
public import Preliminaries.ModulesOnSites.Sheaf.SheafificationTensor
public import Preliminaries.ModulesOnSites.Sheaf.TensorRaisedSymmetry
public import Preliminaries.MoreOnAlgebra.CompleteIntersection.RingMap.Criteria
public import Preliminaries.MoreOnAlgebra.Etale.Height
public import Preliminaries.MoreOnAlgebra.FaithfullyFlatDescent
public import Preliminaries.SetTheory.EssentiallySmallSchemes
public import Preliminaries.Topology.Separation.IsolatedPoint

/-!
# Tensor products of globally presented sheaves of modules

## References

* [Stacks Project, Tag 05NB](https://stacks.math.columbia.edu/tag/05NB)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe u v w

namespace DCAG.SheafOfModules.TensorRaised

open DCAG.CategoryTheory.ColimitComposition

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  [HasWeakSheafify J AddCommGrpCat.{max u v w}]
  [J.WEqualsLocallyBijective AddCommGrpCat.{max u v w}]

/-- The tensor product of two coproducts of copies of the structure sheaf is one, indexed by the
product. -/
private noncomputable def isColimitTensorCofan (R : Sheaf J CommRingCat.{w})
    {I K : Type (max u v w)}
    {F X : SheafOfModules.{max u v w} (DCAG.SheafOfModules.Tensor.ringSheaf R)}
    {ιF : I → (liftedUnit.{u, v, w, max u v w} R ⟶ F)}
    {ιX : K → (liftedUnit.{u, v, w, max u v w} R ⟶ X)}
    (hF : IsColimit (Cofan.mk F ιF)) (hX : IsColimit (Cofan.mk X ιX)) :
    IsColimit (Cofan.mk (f := fun _ : K × I ↦ liftedUnit.{u, v, w, max u v w} R)
      (((DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w, max u v w, max u v w} R).obj F).obj X)
      (fun ⟨k, i⟩ ↦ (ιF i ≫ (rightUnitorRaisedIso.{u, v, w, max u v w} R F).inv) ≫
        ((DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w, max u v w, max u v w} R).obj F).map
          (ιX k))) := by
  have hc1 : IsColimit (Cofan.mk
      (((DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w, max u v w, max u v w} R).obj F).obj
          (liftedUnit.{u, v, w, max u v w} R))
      (fun i ↦ ιF i ≫ (rightUnitorRaisedIso.{u, v, w, max u v w} R F).inv)) :=
    IsColimit.ofIsoColimit hF
      (Cofan.ext (rightUnitorRaisedIso.{u, v, w, max u v w} R F).symm fun _ ↦ rfl)
  have hc2 : IsColimit (Cofan.mk
      (((DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w, max u v w, max u v w} R).obj F).obj X)
      (fun k ↦ ((DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w, max u v w, max u v w} R).obj
          F).map (ιX k))) :=
    (Cofan.isColimitMapCoconeEquiv ((DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w, max u v w,
        max u v w} R).obj F) _
      (Cofan.mk X ιX)).toFun
      (isColimitOfPreserves ((DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w, max u v w, max u v
          w} R).obj F) hX)
  exact Cofan.IsColimit.prod
    (fun _ ↦ Cofan.mk _ (fun i ↦ ιF i ≫ (rightUnitorRaisedIso.{u, v, w, max u v w} R F).inv))
    (fun _ ↦ hc1) _ hc2

private theorem comp_comp_eq_zero_of_coprod {C : Type*} [Category* C] [HasZeroMorphisms C]
    {Y V X Z W Z' : C} [HasBinaryCoproduct Y V] {d : Y ⨿ V ⟶ X} {f : Y ⟶ X} {g : V ⟶ X}
    {p : X ⟶ Z} {q : Z ⟶ W} {b : V ⟶ Z'} {a : Z' ⟶ Z} (hf : coprod.inl ≫ d = f)
    (hg : coprod.inr ≫ d = g) (hp : f ≫ p = 0) (hs : g ≫ p = b ≫ a) (hq : a ≫ q = 0) :
    d ≫ p ≫ q = 0 := by
  refine coprod.hom_ext ?_ ?_
  · rw [comp_zero, ← Category.assoc, hf, ← Category.assoc, hp, zero_comp]
  · rw [comp_zero, ← Category.assoc, hg, ← Category.assoc, hs, Category.assoc, hq, comp_zero]

omit [J.HasSheafCompose (forget₂ CommRingCat RingCat)] in
/-- The tensor product of two sheaves of modules with global presentations has a global
presentation. -/
theorem hasGlobalPresentation_of_tensorIso (R : Sheaf J CommRingCat.{w})
    (A B M : SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf R))
    (e : SheafOfModules.uliftForPresentation.{u, v, w, w, max u v w} M ≅
      (((DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w, max u v w, max u v w} R).obj
          (SheafOfModules.uliftForPresentation.{u, v, w, w, max u v w} A)).obj
          (SheafOfModules.uliftForPresentation.{u, v, w, w, max u v w} B) :
        SheafOfModules.{max u v w} (DCAG.SheafOfModules.Tensor.ringSheaf R)))
    (hA : A.HasGlobalPresentation) (hB : B.HasGlobalPresentation) :
    M.HasGlobalPresentation := by
  classical
  obtain ⟨I, K, P, Q, ι, κ, hP, hQ, a, b, hab, hc⟩ := hA
  obtain ⟨I', K', P', Q', ι', κ', hP', hQ', a', b', hab', hc'⟩ := hB
  let uA := SheafOfModules.uliftForPresentation.{u, v, w, w, max u v w} A
  let uB := SheafOfModules.uliftForPresentation.{u, v, w, w, max u v w} B
  let T := DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w, max u v w, max u v w} R
  let p₁ := (T.obj P).map b'
  let q := (T.map b).app uB
  have hyp₁ : (T.obj P).map a' ≫ p₁ = 0 := by rw [← Functor.map_comp, hab', Functor.map_zero]
  have hwq : (T.map a).app uB ≫ q = 0 := by
    change (T.flip.obj uB).map a ≫ (T.flip.obj uB).map b = 0
    rw [← Functor.map_comp, hab, Functor.map_zero]
  have hcp₁ := isColimitCoforkMapOfIsColimit' (T.obj P) hab' hc'.some
  have hcq := isColimitCoforkMapOfIsColimit' (T.flip.obj uB) hab hc.some
  have hb'epi : Epi b' := by simpa using epi_of_isColimit_cofork hc'.some
  have hepi : Epi ((T.obj Q).map b') := preserves_epi_of_preservesColimit (T.obj Q) b'
  have hsq : (T.map a).app P' ≫ p₁ = (T.obj Q).map b' ≫ (T.map a).app uB :=
    ((T.map a).naturality b').symm
  let d : (T.obj P).obj Q' ⨿ (T.obj Q).obj P' ⟶ (T.obj P).obj P' :=
    coprod.desc ((T.obj P).map a') ((T.map a).app P')
  have hjY : coprod.inl ≫ d = (T.obj P).map a' := coprod.inl_desc _ _
  have hjV : coprod.inr ≫ d = (T.map a).app P' := coprod.inr_desc _ _
  have hd : d ≫ p₁ ≫ q = 0 := comp_comp_eq_zero_of_coprod hjY hjV hyp₁ hsq hwq
  have hcoker := isColimitCokernelComp hcp₁ hcq hsq hjY hjV hd
  have hd' : d ≫ (p₁ ≫ q) ≫ e.inv = 0 := by rw [← Category.assoc, hd, zero_comp]
  have hcoker' := isColimitCokernelCompIso e.symm hcoker hd'
  have hEE := isColimitCofanSum (isColimitTensorCofan.{u, v, w} R hP.some hQ'.some)
    (isColimitTensorCofan.{u, v, w} R hQ.some hP'.some) (coprodIsCoprod _ _)
  exact ⟨_, _, _, _, _, _, ⟨isColimitTensorCofan.{u, v, w} R hP.some hP'.some⟩, ⟨hEE⟩, d,
    (p₁ ≫ q) ≫ e.inv, hd', ⟨hcoker'⟩⟩

end DCAG.SheafOfModules.TensorRaised

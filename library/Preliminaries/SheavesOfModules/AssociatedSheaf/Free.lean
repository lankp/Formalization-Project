/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Modules/AssociatedSheaf/Free.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.AssociatedSheafComparison
public import Preliminaries.Tags.StacksAttribute

/-!
# The sheaf associated to a free module

The sheaf `ℱ_M` associated to an `R`-module `M`, for `R → Γ(X, 𝒪)`, is the sheafification of `U ↦
𝒪(U) ⊗_R M`.

## Main definitions

* `DCAG.AssociatedSheaf.freeCorepresentable`: the free sheaf of modules on `I` corepresents `G ↦ (I
  → Γ(X, G))`.
* `DCAG.AssociatedSheaf.associatedSheafFreeCorepresentable`: the sheaf associated to the free
  `R`-module on `I` corepresents `G ↦ (I → Γ(X, G))`.
* `DCAG.AssociatedSheaf.freeIsoAssociatedSheaf`: the free sheaf of modules on `I` is the sheaf
  associated to the free `R`-module on `I`.

## Main results

* `DCAG.AssociatedSheaf.preservesColimitsOfSize_associatedSheafFunctor`: the functor `M ↦ ℱ_M`
  commutes with colimits.

## References

* [Stacks Project, Tag 01BH](https://stacks.math.columbia.edu/tag/01BH)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

namespace DCAG.AssociatedSheaf

universe u v w

section Corepresentable

variable {D : Type w} [Category.{v} D] {F : D ⥤ Type u} {A B : D}

/-- Two objects that corepresent the same functor are isomorphic. -/
def corepresentableIso (e : F.CorepresentableBy A) (e' : F.CorepresentableBy B) : A ≅ B where
  hom := e.homEquiv.symm (e'.homEquiv (𝟙 B))
  inv := e'.homEquiv.symm (e.homEquiv (𝟙 A))
  hom_inv_id := e.homEquiv.injective (by
    rw [e.homEquiv_comp, Equiv.apply_symm_apply, ← e'.homEquiv_comp, Category.id_comp,
      Equiv.apply_symm_apply])
  inv_hom_id := e'.homEquiv.injective (by
    rw [e'.homEquiv_comp, Equiv.apply_symm_apply, ← e.homEquiv_comp, Category.id_comp,
      Equiv.apply_symm_apply])

/-- The morphism of `corepresentableIso` corresponds to the identity. -/
lemma homEquiv_corepresentableIso_hom (e : F.CorepresentableBy A) (e' : F.CorepresentableBy B) :
    e.homEquiv (corepresentableIso e e').hom = e'.homEquiv (𝟙 B) :=
  e.homEquiv.apply_symm_apply _

end Corepresentable

attribute [local instance] hasModuleSheafify moduleSheafifyWEqualsLocallyBijective

variable (X : RingedSpace.{u, u})

/-- The inclusion of the open set `U` in `X`, in the opposite category. -/
def resTop (U : (Opens X.carrier)ᵒᵖ) : op (⊤ : Opens X.carrier) ⟶ U :=
  (homOfLE (show U.unop ≤ ⊤ from le_top)).op

/-- The composition of `resTop X U` with `U ⟶ V` is `resTop X V`. -/
lemma resTop_comp {U V : (Opens X.carrier)ᵒᵖ} (f : U ⟶ V) : resTop X U ≫ f = resTop X V :=
  Subsingleton.elim _ _

/-- The morphism `resTop` of the whole space is the identity. -/
lemma resTop_top : resTop X (op (⊤ : Opens X.carrier)) = 𝟙 _ := Subsingleton.elim _ _

variable (M : SheafOfModules.{u} (structureSheafRing X))

/-- The compatible family of sections that a section over `X` gives. -/
def ofTop (x : M.val.obj (op ⊤)) : M.sections :=
  PresheafOfModules.sectionsMk (fun U ↦ M.val.map (resTop X U) x) (fun {U _} f ↦
    ((PresheafOfModules.map_comp_apply _ (resTop X U) f x).symm.trans
      (PresheafOfModules.congr_map_apply _ (resTop_comp X f) x)))

/-- The map `ofTop` is natural in the module. -/
lemma sectionsMap_ofTop {N : SheafOfModules.{u} (structureSheafRing X)}
    (g : M ⟶ N) (x : M.val.obj (op ⊤)) :
    SheafOfModules.sectionsMap g (ofTop X M x) = ofTop X N (g.val.app (op ⊤) x) := by
  ext U
  exact PresheafOfModules.naturality_apply g.val (resTop X U) x

/-- Compatible families of sections are the sections over `X`. -/
def sectionsEvalTop : M.sections ≃ (M.val.obj (op ⊤) : Type u) where
  toFun s := s.val (op ⊤)
  invFun x := ofTop X M x
  left_inv s := by
    ext U
    exact s.property (resTop X U)
  right_inv x := by
    exact (PresheafOfModules.congr_map_apply _ (resTop_top X) x).trans
      (Functor.map_id_apply M.val.presheaf (op ⊤) x)

variable {X}

/-- The functor `G ↦ (I → Γ(X, G))`. -/
def freeGeneratorFunctor (I : Type u) :
    SheafOfModules.{u} (structureSheafRing X) ⥤ Type u where
  obj G := I → G.sections
  map {_ _} g := ↾(fun (s : I → _) i ↦ SheafOfModules.sectionsMap g (s i))

variable (X) {R : Type u} [CommRing R] (α : R →+* X.presheaf.obj (op ⊤))

/-- The free sheaf of modules on `I` corepresents `G ↦ (I → Γ(X, G))`. -/
def freeCorepresentable (I : Type u) :
    (freeGeneratorFunctor (X := X) I).CorepresentableBy
      (SheafOfModules.free (R := structureSheafRing X) I) where
  homEquiv {G} := SheafOfModules.freeHomEquiv G
  homEquiv_comp g f := by
    funext i
    exact SheafOfModules.freeHomEquiv_comp_apply f g i

/-- The sheaf associated to the free `R`-module on `I` corepresents `G ↦ (I → Γ(X, G))`. -/
def associatedSheafFreeCorepresentable (I : Type u) :
    (freeGeneratorFunctor (X := X) I).CorepresentableBy
      ((associatedSheafFunctor.{u, u} X α).obj ((ModuleCat.free R).obj I)) where
  homEquiv {G} :=
    ((associatedSheafAdjunction.{u, u} X α).homEquiv _ G).trans
      ((ModuleCat.freeHomEquiv.trans TypeCat.homEquiv).trans
        (Equiv.piCongrRight fun _ ↦
          (((sectionsEvalTop X G).symm :
            ((globalSectionsFunctor.{u, u} X α).obj G : Type u) ≃ G.sections))))
  homEquiv_comp {G G'} g f := by
    funext i
    dsimp only [Equiv.trans_apply, Equiv.piCongrRight_apply]
    rw [(associatedSheafAdjunction.{u, u} X α).homEquiv_naturality_right]
    exact (sectionsMap_ofTop X G g _).symm

/-- The free sheaf of modules on `I` is the sheaf associated to the free `R`-module on `I`. -/
def freeIsoAssociatedSheaf (I : Type u) :
    SheafOfModules.free (R := structureSheafRing X) I ≅
      (associatedSheafFunctor.{u, u} X α).obj ((ModuleCat.free R).obj I) :=
  corepresentableIso (freeCorepresentable X I) (associatedSheafFreeCorepresentable X α I)

/-- The isomorphism `freeIsoAssociatedSheaf` sends basis sections to basis elements. -/
lemma freeIsoAssociatedSheaf_hom_app_top (I : Type u) (i : I) :
    (freeIsoAssociatedSheaf X α I).hom.val.app (op ⊤)
        ((SheafOfModules.ιFree (R := structureSheafRing X) i).val.app (op ⊤)
          (1 : (structureSheafRing X).obj.obj (op ⊤))) =
      (associatedSheafAdjunction.{u, u} X α).unit.app ((ModuleCat.free R).obj I)
        (Finsupp.single i (1 : R)) := by
  have h := congrFun
    (homEquiv_corepresentableIso_hom (freeCorepresentable X I)
      (associatedSheafFreeCorepresentable X α I)) i
  have h' := congrArg (fun s ↦ PresheafOfModules.sections.eval s (op ⊤)) h
  refine h'.trans ?_
  dsimp only [associatedSheafFreeCorepresentable, Equiv.trans_apply, Equiv.piCongrRight_apply]
  rw [(associatedSheafAdjunction.{u, u} X α).homEquiv_id]
  exact (sectionsEvalTop X _).right_inv _

/-- The functor `M ↦ ℱ_M` is a left adjoint. -/
theorem isLeftAdjoint_associatedSheafFunctor :
    (associatedSheafFunctor.{u, u} X α).IsLeftAdjoint :=
  (associatedSheafAdjunction.{u, u} X α).isLeftAdjoint

/-- The functor `M ↦ ℱ_M` commutes with colimits. -/
@[stacks 01BH "the functor M ↦ ℱ_M commutes with arbitrary colimits"]
instance preservesColimitsOfSize_associatedSheafFunctor :
    PreservesColimitsOfSize.{w, w} (associatedSheafFunctor.{u, max u v} X α) :=
  (associatedSheafAdjunction.{u, v} X α).leftAdjoint_preservesColimits

end DCAG.AssociatedSheaf

/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Descent/QuasiCoherentSectionsModule.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.Descent.Topologies.AssociatedModuleOnSite

/-!
# The sections of the pullbacks of a quasi-coherent module as a presheaf of modules

Let $F$ be a quasi-coherent module on a scheme $S$. The presheaf $T \mapsto \Gamma(T, F_T)$ on a
site of schemes over $S$ is a presheaf of modules over $T \mapsto \Gamma(T, \mathcal{O}_T)$.

## Main definitions

* `AlgebraicGeometry.quasiCoherentSectionsModule`: the module structure on the values.
* `AlgebraicGeometry.quasiCoherentSectionsPresheafOfModules`: the presheaf of modules.

## References

* [Stacks Project, Tag 03DS](https://stacks.math.columbia.edu/tag/03DS)
* [Stacks Project, Tag 03DU](https://stacks.math.columbia.edu/tag/03DU)
-/

@[expose] public section

open CategoryTheory Opposite
open scoped AlgebraicGeometry

universe u

namespace AlgebraicGeometry

/-- The module structure of $\Gamma(T, F_T)$ over $\Gamma(T, \mathcal{O}_T)$. -/
@[instance_reducible]
noncomputable def quasiCoherentSectionsModule (S : Scheme.{u}) (F : S.Modules)
    {C : Type (u + 1)} [Category.{u} C] (toOver : C ⥤ Over S) (X : Cᵒᵖ) :
    Module ((DCAG.Sites.structurePresheaf S toOver).obj X)
      ((DCAG.Sites.associatedPresheaf S F toOver).obj X) := by
  change Module Γ((toOver.op.obj X).unop.left, ⊤)
    ((quasiCoherentPresheaf S F).functor.obj (toOver.op.obj X))
  exact ((quasiCoherentPresheaf S F).objIso
    (toOver.op.obj X)).addCommGroupIsoToAddEquiv.module _

/-- The isomorphisms with $\Gamma(T, F_T)$ turn the restriction maps of `quasiCoherentPresheaf` into
pullback of sections. -/
private theorem objIso_hom_map (S : Scheme.{u}) (F : S.Modules)
    {X Y : (Over S)ᵒᵖ} (g : X ⟶ Y) (z : (quasiCoherentPresheaf S F).functor.obj X) :
    ((quasiCoherentPresheaf S F).objIso Y).hom ((quasiCoherentPresheaf S F).functor.map g z) =
      pullbackSectionsMap F g.unop (((quasiCoherentPresheaf S F).objIso X).hom z) :=
  ConcreteCategory.congr_hom
    ((Iso.inv_comp_eq _).mp ((quasiCoherentPresheaf S F).map_objIso g)) z

/-- The isomorphism with $\Gamma(T, F_T)$ is linear for `quasiCoherentSectionsModule`. -/
private theorem objIso_hom_smul (S : Scheme.{u}) (F : S.Modules)
    {C : Type (u + 1)} [Category.{u} C] (toOver : C ⥤ Over S) (X : Cᵒᵖ)
    (r : (DCAG.Sites.structurePresheaf S toOver).obj X)
    (m : (DCAG.Sites.associatedPresheaf S F toOver).obj X) :
    letI := quasiCoherentSectionsModule S F toOver X
    ((quasiCoherentPresheaf S F).objIso (toOver.op.obj X)).hom (r • m) =
      (show Γ((toOver.obj X.unop).left, ⊤) from r) •
        ((quasiCoherentPresheaf S F).objIso (toOver.op.obj X)).hom m :=
  ((quasiCoherentPresheaf S F).objIso
    (toOver.op.obj X)).addCommGroupIsoToAddEquiv.apply_symm_apply _

/-- The restriction maps of $T \mapsto \Gamma(T, F_T)$ are semilinear over those of
$T \mapsto \Gamma(T, \mathcal{O}_T)$. -/
theorem quasiCoherentSectionsPresheaf_map_smul (S : Scheme.{u}) (F : S.Modules)
    {C : Type (u + 1)} [Category.{u} C] (toOver : C ⥤ Over S) {X Y : Cᵒᵖ}
    (f : X ⟶ Y) (r : (DCAG.Sites.structurePresheaf S toOver).obj X)
    (m : (DCAG.Sites.associatedPresheaf S F toOver).obj X) :
    letI := quasiCoherentSectionsModule S F toOver X
    letI := quasiCoherentSectionsModule S F toOver Y
    (DCAG.Sites.associatedPresheaf S F toOver).map f (r • m) =
      (DCAG.Sites.structurePresheaf S toOver).map f r •
        (DCAG.Sites.associatedPresheaf S F toOver).map f m := by
  refine ((quasiCoherentPresheaf S F).objIso
    (toOver.op.obj Y)).addCommGroupIsoToAddEquiv.injective ?_
  refine (objIso_hom_map S F (toOver.op.map f) _).trans ?_
  refine (congrArg _ (objIso_hom_smul S F toOver X r m)).trans ?_
  refine (pullbackSectionsMap_smul F (toOver.op.map f).unop _ _).trans ?_
  refine Eq.trans ?_ (objIso_hom_smul S F toOver Y _ _).symm
  exact congrArg _ (objIso_hom_map S F (toOver.op.map f) m).symm

/-- The presheaf of modules $T \mapsto \Gamma(T, F_T)$ over $T \mapsto \Gamma(T, \mathcal{O}_T)$. -/
noncomputable def quasiCoherentSectionsPresheafOfModules (S : Scheme.{u}) (F : S.Modules)
    {C : Type (u + 1)} [Category.{u} C] (toOver : C ⥤ Over S) :
    PresheafOfModules.{u} (DCAG.Sites.structurePresheaf S toOver) :=
  letI : ∀ X, Module ((DCAG.Sites.structurePresheaf S toOver).obj X)
      ((DCAG.Sites.associatedPresheaf S F toOver).obj X) :=
    fun X ↦ quasiCoherentSectionsModule S F toOver X
  PresheafOfModules.ofPresheaf (DCAG.Sites.associatedPresheaf S F toOver)
    (by intro _ _ f r m; exact quasiCoherentSectionsPresheaf_map_smul S F toOver f r m)

/-- The presheaf of abelian groups underlying `quasiCoherentSectionsPresheafOfModules` is
`DCAG.Sites.associatedPresheaf`. -/
@[simp]
theorem quasiCoherentSectionsPresheafOfModules_presheaf (S : Scheme.{u}) (F : S.Modules)
    {C : Type (u + 1)} [Category.{u} C] (toOver : C ⥤ Over S) :
    (quasiCoherentSectionsPresheafOfModules S F toOver).presheaf =
      DCAG.Sites.associatedPresheaf S F toOver :=
  rfl

end AlgebraicGeometry

/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/RingedToposModulesCompIso.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.RingedToposModulesComp
public import Preliminaries.ModulesOnSites.ToposThickening.Trivialization.AdjunctionForget
public import Preliminaries.ModulesOnSites.ToposThickening.Trivialization.RingedToposComp
public import Preliminaries.SitesAndSheaves.RingedLocalization.RingedToposHomModules

/-!
# Composition of direct and of inverse images of sheaves of modules

Let `φ` and `ψ` be composable morphisms of ringed topoi and `χ` a morphism whose direct image of
sheaves of sets is isomorphic to the composite of those of `φ` and `ψ`, compatibly with the
structure maps.

## Main definitions

* `DCAG.Sheaves.RingedToposModules.pushforwardModulesCompIsoApp`: the direct image of a sheaf of
  modules along `χ` is its successive direct image along `φ` and `ψ`.
* `DCAG.Sheaves.ToposPullback.pullbackModuleCompIso`: successive inverse images of sheaves of
  modules are the inverse image under the composite.

## References

* [Stacks Project, Tag 03D6](https://stacks.math.columbia.edu/tag/03D6)
* [Stacks Project, Tag 03D7](https://stacks.math.columbia.edu/tag/03D7)
* [Stacks Project, Tag 03D2](https://stacks.math.columbia.edu/tag/03D2)
* [Stacks Project, Tag 01D3](https://stacks.math.columbia.edu/tag/01D3)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open DCAG.Sheaves.ToposPullback DCAG.Sheaves.ToposPushforward

namespace AlgebraicGeometry.RingedToposHom

universe v u w v' u' w'

variable {X : RingedTopos.{v, u, w}} {Y : RingedTopos.{v', u', w'}}
  [X.J.HasSheafCompose (forget RingCat.{w})]
  [Y.J.HasSheafCompose (forget RingCat.{w'})]
  [X.J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  [Y.J.HasSheafCompose (forget₂ CommRingCat.{w'} RingCat.{w'})]

/-- The structure map of `RingedToposHom.toRingedToposModulesHom` is that of the morphism of ringed
topoi, on sheaves of sets. -/
theorem ringFsharp_forget (f : RingedToposHom X Y) :
    (sheafCompose Y.J (forget RingCat.{w'})).map f.ringFsharp = Y.forgetRing.map f.fSharp :=
  (ringSheafMap_ringFsharp f).trans
    ((congrArg (fun m ↦ (f.toToposHom.adj.homEquiv _ _) m)
      (fSharpInverseImage_forget_homEquiv f)).trans (Equiv.apply_symm_apply _ _))

end AlgebraicGeometry.RingedToposHom

namespace DCAG.Sheaves.RingedToposModules

universe t w w' w'' v u v' u' v'' u''

section Pushforward

variable {X : RingedTopos.{v, u, w}} {Y : RingedTopos.{v', u', w'}}
  [X.J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  [Y.J.HasSheafCompose (forget₂ CommRingCat.{w'} RingCat.{w'})]
  [X.J.HasSheafCompose (forget RingCat.{w})] [Y.J.HasSheafCompose (forget RingCat.{w'})]
  [X.J.HasSheafCompose (forget AddCommGrpCat.{w})]
  [Y.J.HasSheafCompose (forget AddCommGrpCat.{w'})]
  (f : RingedToposHom X Y)

/-- The direct-image form `f♯ : O_D ⟶ f_*O_C` of the structure map of a morphism of ringed topoi, on
underlying sheaves of sets. -/
noncomputable def fSharpSet :
    Sheaf.ringSheaf (DCAG.SheafOfModules.Tensor.ringSheaf Y.O) ⟶
      f.toToposHom.pushforward.obj (Sheaf.ringSheaf (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) :=
  (sheafCompose Y.J (forget RingCat.{w'})).map f.fSharp

variable (M : SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf X.O))

/-- The addition on the image under `P` of the direct image is that on the image under `f_* ⋙ P`. -/
lemma moduleAddObj_pushforwardModules (P : Sheaf Y.J (Type w') ⥤ Type t)
    [PreservesFiniteProducts P]
    (x y : P.obj (Sheaf.moduleSheaf (DCAG.SheafOfModules.Tensor.ringSheaf Y.O)
      ((pushforwardModules f).obj M))) :
    Sheaf.moduleAddObj (DCAG.SheafOfModules.Tensor.ringSheaf Y.O) ((pushforwardModules f).obj M) P
        x y =
      Sheaf.moduleAddObj (DCAG.SheafOfModules.Tensor.ringSheaf X.O) M
        (f.toToposHom.pushforward ⋙ P) x y :=
  DCAG.Sheaves.ToposPullback.moduleAddObj_pullbackModuleObj Y.J f.toToposHom.pushforward
    (inverseImageRingSheaf f.toToposHom (DCAG.SheafOfModules.Tensor.ringSheaf Y.O))
    ((SheafOfModules.restrictScalars f.fSharpInverseImage).obj M) P x y

/-- `DCAG.Sheaves.RingedToposModules.moduleSMulObj_pushforwardModules` with the structure map
written as `DCAG.Sheaves.RingedToposModules.fSharpSet`. -/
lemma moduleSMulObj_pushforwardModules_fSharpSet (P : Sheaf Y.J (Type w') ⥤ Type t)
    [PreservesFiniteProducts P]
    (r : P.obj (Sheaf.ringSheaf (DCAG.SheafOfModules.Tensor.ringSheaf Y.O)))
    (m : P.obj (Sheaf.moduleSheaf (DCAG.SheafOfModules.Tensor.ringSheaf Y.O)
      ((pushforwardModules f).obj M))) :
    Sheaf.moduleSMulObj (DCAG.SheafOfModules.Tensor.ringSheaf Y.O) ((pushforwardModules f).obj M)
        P r m =
      Sheaf.moduleSMulObj (DCAG.SheafOfModules.Tensor.ringSheaf X.O) M
        (f.toToposHom.pushforward ⋙ P) (P.map (fSharpSet f) r) m :=
  moduleSMulObj_pushforwardModules f M P r m

/-- The addition on the sections of a direct image of a sheaf of modules is the addition of
the original module, transported along the geometric direct image. -/
lemma pushforwardModules_add (V : Y.Cᵒᵖ)
    (x y : (Sheaf.sectionsFunctor Y.J V).obj
      (Sheaf.moduleSheaf (DCAG.SheafOfModules.Tensor.ringSheaf Y.O)
        ((pushforwardModules f).obj M))) :
    x + y =
      Sheaf.moduleAddObj (DCAG.SheafOfModules.Tensor.ringSheaf X.O) M
        (f.toToposHom.pushforward ⋙ Sheaf.sectionsFunctor Y.J V) x y :=
  (Sheaf.sectionsFunctor_map_moduleAddHom (DCAG.SheafOfModules.Tensor.ringSheaf Y.O)
      ((pushforwardModules f).obj M) V x y).symm.trans
    (moduleAddObj_pushforwardModules f M (Sheaf.sectionsFunctor Y.J V) x y)

/-- `DCAG.Sheaves.RingedToposModules.pushforwardModules_smul` with the structure map written
as `DCAG.Sheaves.RingedToposModules.fSharpSet`. -/
lemma pushforwardModules_smul_fSharpSet (V : Y.Cᵒᵖ)
    (r : (Sheaf.sectionsFunctor Y.J V).obj
      (Sheaf.ringSheaf (DCAG.SheafOfModules.Tensor.ringSheaf Y.O)))
    (x : (Sheaf.sectionsFunctor Y.J V).obj
      (Sheaf.moduleSheaf (DCAG.SheafOfModules.Tensor.ringSheaf Y.O)
        ((pushforwardModules f).obj M))) :
    r • x =
      Sheaf.moduleSMulObj (DCAG.SheafOfModules.Tensor.ringSheaf X.O) M
        (f.toToposHom.pushforward ⋙ Sheaf.sectionsFunctor Y.J V)
        ((Sheaf.sectionsFunctor Y.J V).map (fSharpSet f) r) x :=
  pushforwardModules_smul f M V r x

end Pushforward

section Composition

variable {X : RingedTopos.{v, u, w}} {Y : RingedTopos.{v', u', w'}}
    {Z : RingedTopos.{v'', u'', w''}}
  [X.J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  [Y.J.HasSheafCompose (forget₂ CommRingCat.{w'} RingCat.{w'})]
  [Z.J.HasSheafCompose (forget₂ CommRingCat.{w''} RingCat.{w''})]
  [X.J.HasSheafCompose (forget RingCat.{w})] [Y.J.HasSheafCompose (forget RingCat.{w'})]
  [Z.J.HasSheafCompose (forget RingCat.{w''})]
  [X.J.HasSheafCompose (forget AddCommGrpCat.{w})]
  [Y.J.HasSheafCompose (forget AddCommGrpCat.{w'})]
  [Z.J.HasSheafCompose (forget AddCommGrpCat.{w''})]
  (φ : RingedToposHom X Y) (ψ : RingedToposHom Y Z) (χ : RingedToposHom X Z)

/-- The structure map of a composite of two morphisms of ringed topoi, on underlying sheaves of
sets: `ψ♯` followed by the direct image under `ψ` of `φ♯`. -/
noncomputable def fSharpSetComp :
    Sheaf.ringSheaf (DCAG.SheafOfModules.Tensor.ringSheaf Z.O) ⟶
      (φ.toToposHom.pushforward ⋙ ψ.toToposHom.pushforward).obj
        (Sheaf.ringSheaf (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) :=
  fSharpSet ψ ≫ ψ.toToposHom.pushforward.map (fSharpSet φ)

variable (M : SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf X.O))

/-- The addition on the sections of a twice-pushed-forward sheaf of modules is the addition of
the original module, transported along the two geometric direct images in succession. -/
lemma pushforwardModules_comp_add (V : Z.Cᵒᵖ)
    (x y : (Sheaf.sectionsFunctor Z.J V).obj
      (Sheaf.moduleSheaf (DCAG.SheafOfModules.Tensor.ringSheaf Z.O)
      ((pushforwardModules ψ).obj ((pushforwardModules φ).obj M)))) :
    x + y =
      Sheaf.moduleAddObj (DCAG.SheafOfModules.Tensor.ringSheaf X.O) M
        ((φ.toToposHom.pushforward ⋙ ψ.toToposHom.pushforward) ⋙
          Sheaf.sectionsFunctor Z.J V) x y :=
  (pushforwardModules_add ψ ((pushforwardModules φ).obj M) V x y).trans
    (moduleAddObj_pushforwardModules φ M
      (ψ.toToposHom.pushforward ⋙ Sheaf.sectionsFunctor Z.J V) x y)

/-- The scalar multiplication on the sections of a successive direct image is the one of the module,
composed with the composite structure map. -/
lemma pushforwardModules_comp_smul (V : Z.Cᵒᵖ)
    (r : (Sheaf.sectionsFunctor Z.J V).obj
      (Sheaf.ringSheaf (DCAG.SheafOfModules.Tensor.ringSheaf Z.O)))
    (x : (Sheaf.sectionsFunctor Z.J V).obj
      (Sheaf.moduleSheaf (DCAG.SheafOfModules.Tensor.ringSheaf Z.O)
      ((pushforwardModules ψ).obj ((pushforwardModules φ).obj M)))) :
    r • x =
      Sheaf.moduleSMulObj (DCAG.SheafOfModules.Tensor.ringSheaf X.O) M
        ((φ.toToposHom.pushforward ⋙ ψ.toToposHom.pushforward) ⋙
          Sheaf.sectionsFunctor Z.J V)
        ((Sheaf.sectionsFunctor Z.J V).map (fSharpSetComp φ ψ) r) x := by
  refine Eq.trans
    (pushforwardModules_smul_fSharpSet ψ ((pushforwardModules φ).obj M) V r x) ?_
  refine Eq.trans (moduleSMulObj_pushforwardModules_fSharpSet φ M
    (ψ.toToposHom.pushforward ⋙ Sheaf.sectionsFunctor Z.J V) _ x) ?_
  exact congrArg (fun z ↦ Sheaf.moduleSMulObj (DCAG.SheafOfModules.Tensor.ringSheaf X.O) M
      ((φ.toToposHom.pushforward ⋙ ψ.toToposHom.pushforward) ⋙
        Sheaf.sectionsFunctor Z.J V) z x)
    ((Sheaf.sectionsFunctor Z.J V).map_comp_apply (fSharpSet ψ)
      (ψ.toToposHom.pushforward.map (fSharpSet φ)) r).symm

/-- The morphism `σ` at the sheaf of sets of `M`, from the successive direct image to the direct
image along `χ`. -/
noncomputable def pushforwardComparisonSheafHom
    (σ : φ.toToposHom.pushforward ⋙ ψ.toToposHom.pushforward ⟶ χ.toToposHom.pushforward) :
    Sheaf.moduleSheaf (DCAG.SheafOfModules.Tensor.ringSheaf Z.O)
        ((pushforwardModules ψ).obj ((pushforwardModules φ).obj M)) ⟶
      Sheaf.moduleSheaf (DCAG.SheafOfModules.Tensor.ringSheaf Z.O)
        ((pushforwardModules χ).obj M) :=
  σ.app (Sheaf.moduleSheaf (DCAG.SheafOfModules.Tensor.ringSheaf X.O) M)

/-- `DCAG.Sheaves.RingedToposModules.pushforwardComparisonSheafHom` for a comparison in the
other direction. -/
noncomputable def pushforwardComparisonSheafHomSymm
    (σ : χ.toToposHom.pushforward ⟶ φ.toToposHom.pushforward ⋙ ψ.toToposHom.pushforward) :
    Sheaf.moduleSheaf (DCAG.SheafOfModules.Tensor.ringSheaf Z.O) ((pushforwardModules χ).obj M) ⟶
      Sheaf.moduleSheaf (DCAG.SheafOfModules.Tensor.ringSheaf Z.O)
        ((pushforwardModules ψ).obj ((pushforwardModules φ).obj M)) :=
  σ.app (Sheaf.moduleSheaf (DCAG.SheafOfModules.Tensor.ringSheaf X.O) M)

/-- A comparison of the geometric direct images is additive on sections, with no compatibility
with the structure maps assumed. -/
lemma sectionsFunctor_map_pushforwardComparison_add (V : Z.Cᵒᵖ)
    (σ : φ.toToposHom.pushforward ⋙ ψ.toToposHom.pushforward ⟶ χ.toToposHom.pushforward)
    (x y : (Sheaf.sectionsFunctor Z.J V).obj
      (Sheaf.moduleSheaf (DCAG.SheafOfModules.Tensor.ringSheaf Z.O)
      ((pushforwardModules ψ).obj ((pushforwardModules φ).obj M)))) :
    (Sheaf.sectionsFunctor Z.J V).map
        (pushforwardComparisonSheafHom φ ψ χ M σ) (x + y) =
      (Sheaf.sectionsFunctor Z.J V).map
          (pushforwardComparisonSheafHom φ ψ χ M σ) x +
        (Sheaf.sectionsFunctor Z.J V).map
          (pushforwardComparisonSheafHom φ ψ χ M σ) y := by
  refine (congrArg ((Sheaf.sectionsFunctor Z.J V).map (pushforwardComparisonSheafHom φ ψ χ M σ))
    (pushforwardModules_comp_add φ ψ M V x y)).trans
    ((Sheaf.moduleAddObj_naturality (DCAG.SheafOfModules.Tensor.ringSheaf X.O) M
      (Functor.whiskerRight σ (Sheaf.sectionsFunctor Z.J V)) x y).trans ?_)
  exact (pushforwardModules_add χ M V _ _).symm

/-- A comparison of the geometric direct images which carries the composite structure map to
the structure map of `χ` is linear on sections. -/
lemma sectionsFunctor_map_pushforwardComparison_smul (V : Z.Cᵒᵖ)
    (σ : φ.toToposHom.pushforward ⋙ ψ.toToposHom.pushforward ⟶ χ.toToposHom.pushforward)
    (hσ : fSharpSetComp φ ψ ≫ σ.app (Sheaf.ringSheaf (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) =
      fSharpSet χ)
    (r : (Sheaf.sectionsFunctor Z.J V).obj
      (Sheaf.ringSheaf (DCAG.SheafOfModules.Tensor.ringSheaf Z.O)))
    (x : (Sheaf.sectionsFunctor Z.J V).obj
      (Sheaf.moduleSheaf (DCAG.SheafOfModules.Tensor.ringSheaf Z.O)
      ((pushforwardModules ψ).obj ((pushforwardModules φ).obj M)))) :
    (Sheaf.sectionsFunctor Z.J V).map
        (pushforwardComparisonSheafHom φ ψ χ M σ) (r • x) =
      r • (Sheaf.sectionsFunctor Z.J V).map
        (pushforwardComparisonSheafHom φ ψ χ M σ) x := by
  refine (congrArg ((Sheaf.sectionsFunctor Z.J V).map (pushforwardComparisonSheafHom φ ψ χ M σ))
    (pushforwardModules_comp_smul φ ψ M V r x)).trans
    ((Sheaf.moduleSMulObj_naturality (DCAG.SheafOfModules.Tensor.ringSheaf X.O) M
      (Functor.whiskerRight σ (Sheaf.sectionsFunctor Z.J V)) _ x).trans ?_)
  refine Eq.trans (congrArg (fun z ↦ Sheaf.moduleSMulObj _ M _ z _)
    (((Sheaf.sectionsFunctor Z.J V).map_comp_apply _ _ r).symm.trans
      (congrArg (fun m ↦ (Sheaf.sectionsFunctor Z.J V).map m r) hσ))) ?_
  exact (pushforwardModules_smul_fSharpSet χ M V r _).symm

/-- A comparison of the geometric direct images in the other direction is additive on
sections. -/
lemma sectionsFunctor_map_pushforwardComparisonSymm_add (V : Z.Cᵒᵖ)
    (σ : χ.toToposHom.pushforward ⟶ φ.toToposHom.pushforward ⋙ ψ.toToposHom.pushforward)
    (x y : (Sheaf.sectionsFunctor Z.J V).obj
      (Sheaf.moduleSheaf (DCAG.SheafOfModules.Tensor.ringSheaf Z.O)
      ((pushforwardModules χ).obj M))) :
    (Sheaf.sectionsFunctor Z.J V).map
        (pushforwardComparisonSheafHomSymm φ ψ χ M σ) (x + y) =
      (Sheaf.sectionsFunctor Z.J V).map
          (pushforwardComparisonSheafHomSymm φ ψ χ M σ) x +
        (Sheaf.sectionsFunctor Z.J V).map
          (pushforwardComparisonSheafHomSymm φ ψ χ M σ) y := by
  refine (congrArg ((Sheaf.sectionsFunctor Z.J V).map (pushforwardComparisonSheafHomSymm φ ψ χ M σ))
    (pushforwardModules_add χ M V x y)).trans
    ((Sheaf.moduleAddObj_naturality (DCAG.SheafOfModules.Tensor.ringSheaf X.O) M
      (Functor.whiskerRight σ (Sheaf.sectionsFunctor Z.J V)) x y).trans ?_)
  exact (pushforwardModules_comp_add φ ψ M V _ _).symm

/-- A comparison of the geometric direct images in the other direction which carries the
structure map of `χ` to the composite structure map is linear on sections. -/
lemma sectionsFunctor_map_pushforwardComparisonSymm_smul (V : Z.Cᵒᵖ)
    (σ : χ.toToposHom.pushforward ⟶ φ.toToposHom.pushforward ⋙ ψ.toToposHom.pushforward)
    (hσ : fSharpSet χ ≫ σ.app (Sheaf.ringSheaf (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) =
      fSharpSetComp φ ψ)
    (r : (Sheaf.sectionsFunctor Z.J V).obj
      (Sheaf.ringSheaf (DCAG.SheafOfModules.Tensor.ringSheaf Z.O)))
    (x : (Sheaf.sectionsFunctor Z.J V).obj
      (Sheaf.moduleSheaf (DCAG.SheafOfModules.Tensor.ringSheaf Z.O)
      ((pushforwardModules χ).obj M))) :
    (Sheaf.sectionsFunctor Z.J V).map
        (pushforwardComparisonSheafHomSymm φ ψ χ M σ) (r • x) =
      r • (Sheaf.sectionsFunctor Z.J V).map
        (pushforwardComparisonSheafHomSymm φ ψ χ M σ) x := by
  refine (congrArg ((Sheaf.sectionsFunctor Z.J V).map (pushforwardComparisonSheafHomSymm φ ψ χ M σ))
    (pushforwardModules_smul_fSharpSet χ M V r x)).trans
    ((Sheaf.moduleSMulObj_naturality (DCAG.SheafOfModules.Tensor.ringSheaf X.O) M
      (Functor.whiskerRight σ (Sheaf.sectionsFunctor Z.J V)) _ x).trans ?_)
  refine Eq.trans (congrArg (fun z ↦ Sheaf.moduleSMulObj _ M _ z _)
    (((Sheaf.sectionsFunctor Z.J V).map_comp_apply _ _ r).symm.trans
      (congrArg (fun m ↦ (Sheaf.sectionsFunctor Z.J V).map m r) hσ))) ?_
  exact (pushforwardModules_comp_smul φ ψ M V r _).symm

section Iso

variable (τ : φ.toToposHom.pushforward ⋙ ψ.toToposHom.pushforward ≅ χ.toToposHom.pushforward)
  (hτ : fSharpSetComp φ ψ ≫
    τ.hom.app (Sheaf.ringSheaf (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) = fSharpSet χ)

/-- The comparison `ψ_*(φ_*M) ⟶ χ_*M` of sheaves of modules attached to a comparison `τ` of
the geometric direct images carrying the composite structure map to the structure map of
`χ`. -/
noncomputable def pushforwardModulesCompHom :
    (pushforwardModules ψ).obj ((pushforwardModules φ).obj M) ⟶
      (pushforwardModules χ).obj M :=
  ofSheafHom (pushforwardComparisonSheafHom φ ψ χ M τ.hom)
    (fun V ↦ sectionsFunctor_map_pushforwardComparison_add φ ψ χ M V τ.hom)
    (fun V ↦ sectionsFunctor_map_pushforwardComparison_smul φ ψ χ M V τ.hom hτ)

/-- The inverse comparison `χ_*M ⟶ ψ_*(φ_*M)`, attached to `τ.inv`. -/
noncomputable def pushforwardModulesCompInv :
    (pushforwardModules χ).obj M ⟶
      (pushforwardModules ψ).obj ((pushforwardModules φ).obj M) :=
  ofSheafHom (pushforwardComparisonSheafHomSymm φ ψ χ M τ.inv)
    (fun V ↦ sectionsFunctor_map_pushforwardComparisonSymm_add φ ψ χ M V τ.inv)
    (fun V ↦ sectionsFunctor_map_pushforwardComparisonSymm_smul φ ψ χ M V τ.inv (by
      rw [← hτ, Category.assoc, Iso.hom_inv_id_app, Category.comp_id]))

/-- The comparison of sheaves of modules is `τ` on underlying sheaves of sets. -/
theorem moduleSheafFunctor_map_pushforwardModulesCompHom :
    (Sheaf.moduleSheafFunctor (DCAG.SheafOfModules.Tensor.ringSheaf Z.O)).map
        (pushforwardModulesCompHom φ ψ χ M τ hτ) =
      τ.hom.app (Sheaf.moduleSheaf (DCAG.SheafOfModules.Tensor.ringSheaf X.O) M) :=
  rfl

/-- The inverse comparison of sheaves of modules is `τ.inv` on underlying sheaves of sets. -/
theorem moduleSheafFunctor_map_pushforwardModulesCompInv :
    (Sheaf.moduleSheafFunctor (DCAG.SheafOfModules.Tensor.ringSheaf Z.O)).map
        (pushforwardModulesCompInv φ ψ χ M τ hτ) =
      τ.inv.app (Sheaf.moduleSheaf (DCAG.SheafOfModules.Tensor.ringSheaf X.O) M) :=
  rfl

/-- The comparison `ψ_*(φ_*M) ≅ χ_*M` of sheaves of modules attached to `τ`, for a single
module `M`. -/
noncomputable def pushforwardModulesCompIsoApp :
    (pushforwardModules ψ).obj ((pushforwardModules φ).obj M) ≅
      (pushforwardModules χ).obj M where
  hom := pushforwardModulesCompHom φ ψ χ M τ hτ
  inv := pushforwardModulesCompInv φ ψ χ M τ hτ
  hom_inv_id := hom_ext_moduleSheafFunctor (by
    rw [CategoryTheory.Functor.map_comp, moduleSheafFunctor_map_pushforwardModulesCompHom,
      moduleSheafFunctor_map_pushforwardModulesCompInv, CategoryTheory.Functor.map_id]
    exact τ.hom_inv_id_app _)
  inv_hom_id := hom_ext_moduleSheafFunctor (by
    rw [CategoryTheory.Functor.map_comp, moduleSheafFunctor_map_pushforwardModulesCompInv,
      moduleSheafFunctor_map_pushforwardModulesCompHom, CategoryTheory.Functor.map_id]
    exact τ.inv_hom_id_app _)

/-- The component of the comparison is `τ` on underlying sheaves of sets. -/
theorem moduleSheafFunctor_map_pushforwardModulesCompIsoApp_hom :
    (Sheaf.moduleSheafFunctor (DCAG.SheafOfModules.Tensor.ringSheaf Z.O)).map
        (pushforwardModulesCompIsoApp φ ψ χ M τ hτ).hom =
      τ.hom.app (Sheaf.moduleSheaf (DCAG.SheafOfModules.Tensor.ringSheaf X.O) M) :=
  rfl

variable {M}

/-- The comparison `φ_* ⋙ ψ_* ≅ χ_*` of direct images of sheaves of modules attached to a
comparison `τ` of the geometric direct images carrying the composite structure map to the
structure map of `χ`. -/
noncomputable def pushforwardModulesCompIso :
    pushforwardModules φ ⋙ pushforwardModules ψ ≅ pushforwardModules χ :=
  NatIso.ofComponents (fun M ↦ pushforwardModulesCompIsoApp φ ψ χ M τ hτ)
    (fun {M N} α ↦ hom_ext_moduleSheafFunctor (by
      have hsrc : (Sheaf.moduleSheafFunctor (DCAG.SheafOfModules.Tensor.ringSheaf Z.O)).map
            ((pushforwardModules φ ⋙ pushforwardModules ψ).map α) =
          ψ.toToposHom.pushforward.map (φ.toToposHom.pushforward.map
            ((Sheaf.moduleSheafFunctor (DCAG.SheafOfModules.Tensor.ringSheaf X.O)).map α)) :=
        (moduleSheafFunctor_map_pushforwardModules_map ψ
            ((pushforwardModules φ).map α)).trans
          (congrArg ψ.toToposHom.pushforward.map
            (moduleSheafFunctor_map_pushforwardModules_map φ α))
      rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp, hsrc,
        moduleSheafFunctor_map_pushforwardModulesCompIsoApp_hom,
        moduleSheafFunctor_map_pushforwardModulesCompIsoApp_hom,
        moduleSheafFunctor_map_pushforwardModules_map χ α]
      exact τ.hom.naturality
        ((Sheaf.moduleSheafFunctor (DCAG.SheafOfModules.Tensor.ringSheaf X.O)).map α)))

/-- The comparison of direct images of sheaves of modules *is* `τ` on the underlying sheaves of
sets. -/
theorem moduleSheafFunctor_map_pushforwardModulesCompIso_hom_app
    (M : SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) :
    (Sheaf.moduleSheafFunctor (DCAG.SheafOfModules.Tensor.ringSheaf Z.O)).map
        ((pushforwardModulesCompIso φ ψ χ τ hτ).hom.app M) =
      τ.hom.app (Sheaf.moduleSheaf (DCAG.SheafOfModules.Tensor.ringSheaf X.O) M) :=
  rfl

end Iso

end Composition

end DCAG.Sheaves.RingedToposModules

namespace DCAG.Sheaves.ToposPullback

open DCAG.Sheaves.RingedToposModules

universe t ww ww' ww'' vv uu vv' uu' vv'' uu''

section Comp

variable {C : Type uu} [Category.{vv} C] {D : Type uu'} [Category.{vv'} D]
  {E : Type uu''} [Category.{vv''} E]
  (J : GrothendieckTopology C) (K : GrothendieckTopology D) {L : GrothendieckTopology E}
  [J.HasSheafCompose (forget RingCat.{ww})] [K.HasSheafCompose (forget RingCat.{ww'})]
  [L.HasSheafCompose (forget RingCat.{ww''})]
  [J.HasSheafCompose (forget AddCommGrpCat.{ww})]
  [K.HasSheafCompose (forget AddCommGrpCat.{ww'})]
  [L.HasSheafCompose (forget AddCommGrpCat.{ww''})]
  (Φ : Sheaf K (Type ww') ⥤ Sheaf J (Type ww)) [PreservesFiniteProducts Φ]
  (Ψ : Sheaf L (Type ww'') ⥤ Sheaf K (Type ww')) [PreservesFiniteProducts Ψ]
  (R : Sheaf L RingCat.{ww''})

section Module

variable (G : SheafOfModules.{ww''} R)

omit [J.HasSheafCompose (forget RingCat.{ww})] in
/-- The addition maps of the iterated inverse image of a sheaf of modules and of the inverse
image along the composite agree. -/
lemma moduleAddHom_pullbackModuleObj_comp :
    Sheaf.moduleAddHom (pullbackRingSheaf J Φ (pullbackRingSheaf K Ψ R))
        (pullbackModuleObj J Φ (pullbackRingSheaf K Ψ R) (pullbackModuleObj K Ψ R G)) =
      Sheaf.moduleAddHom (pullbackRingSheaf J (Ψ ⋙ Φ) R)
        (pullbackModuleObj J (Ψ ⋙ Φ) R G) := by
  refine Sheaf.hom_ext_sections fun W p ↦ ?_
  rw [← Functor.prodObjMk_map_fst_map_snd (P := Sheaf.sectionsFunctor J W) p]
  exact ((moduleAddObj_pullbackModuleObj J Φ (pullbackRingSheaf K Ψ R)
        (pullbackModuleObj K Ψ R G) (Sheaf.sectionsFunctor J W) _ _).trans
      (moduleAddObj_pullbackModuleObj K Ψ R G (Φ ⋙ Sheaf.sectionsFunctor J W) _ _)).trans
    (moduleAddObj_pullbackModuleObj J (Ψ ⋙ Φ) R G (Sheaf.sectionsFunctor J W) _ _).symm

/-- The scalar multiplications of the successive inverse image and of the inverse image under the
composite are equal. -/
lemma moduleSMulHom_pullbackModuleObj_comp :
    Sheaf.moduleSMulHom (pullbackRingSheaf J Φ (pullbackRingSheaf K Ψ R))
        (pullbackModuleObj J Φ (pullbackRingSheaf K Ψ R) (pullbackModuleObj K Ψ R G)) =
      Sheaf.moduleSMulHom (pullbackRingSheaf J (Ψ ⋙ Φ) R)
        (pullbackModuleObj J (Ψ ⋙ Φ) R G) := by
  refine Sheaf.hom_ext_sections fun W p ↦ ?_
  rw [← Functor.prodObjMk_map_fst_map_snd (P := Sheaf.sectionsFunctor J W) p]
  exact ((moduleSMulObj_pullbackModuleObj J Φ (pullbackRingSheaf K Ψ R)
        (pullbackModuleObj K Ψ R G) (Sheaf.sectionsFunctor J W) _ _).trans
      (moduleSMulObj_pullbackModuleObj K Ψ R G (Φ ⋙ Sheaf.sectionsFunctor J W) _ _)).trans
    (moduleSMulObj_pullbackModuleObj J (Ψ ⋙ Φ) R G (Sheaf.sectionsFunctor J W) _ _).symm

/-- The morphism from the successive inverse image of a sheaf of modules to the inverse image under
the composite, the identity on sheaves of sets. -/
noncomputable def pullbackModuleCompHom :
    pullbackModuleObj J Φ (pullbackRingSheaf K Ψ R) (pullbackModuleObj K Ψ R G) ⟶
      (SheafOfModules.restrictScalars (pullbackRingSheafCompIso J K Φ Ψ R).hom).obj
        (pullbackModuleObj J (Ψ ⋙ Φ) R G) :=
  homEquivSubtype.symm ⟨𝟙 (Φ.obj (Ψ.obj (Sheaf.moduleSheaf R G))),
    ((Category.comp_id (Sheaf.moduleAddHom (pullbackRingSheaf J Φ (pullbackRingSheaf K Ψ R))
            (pullbackModuleObj J Φ (pullbackRingSheaf K Ψ R) (pullbackModuleObj K Ψ R G)))).trans
        (moduleAddHom_pullbackModuleObj_comp J K Φ Ψ R G)).trans
      ((Category.id_comp (Sheaf.moduleAddHom
            (pullbackRingSheaf J Φ (pullbackRingSheaf K Ψ R))
            ((SheafOfModules.restrictScalars
              (pullbackRingSheafCompIso J K Φ Ψ R).hom).obj
                (pullbackModuleObj J (Ψ ⋙ Φ) R G)))).symm.trans
        (congrArg (fun m ↦ m ≫ Sheaf.moduleAddHom
            (pullbackRingSheaf J Φ (pullbackRingSheaf K Ψ R))
            ((SheafOfModules.restrictScalars
              (pullbackRingSheafCompIso J K Φ Ψ R).hom).obj (pullbackModuleObj J (Ψ ⋙ Φ) R G)))
          (Limits.prod.map_id_id (X := Φ.obj (Ψ.obj (Sheaf.moduleSheaf R G)))
            (Y := Φ.obj (Ψ.obj (Sheaf.moduleSheaf R G)))).symm)),
    ((Category.comp_id (Sheaf.moduleSMulHom (pullbackRingSheaf J Φ (pullbackRingSheaf K Ψ R))
            (pullbackModuleObj J Φ (pullbackRingSheaf K Ψ R) (pullbackModuleObj K Ψ R G)))).trans
        (moduleSMulHom_pullbackModuleObj_comp J K Φ Ψ R G)).trans
      ((Category.id_comp (Sheaf.moduleSMulHom
            (pullbackRingSheaf J Φ (pullbackRingSheaf K Ψ R))
            ((SheafOfModules.restrictScalars
              (pullbackRingSheafCompIso J K Φ Ψ R).hom).obj
                (pullbackModuleObj J (Ψ ⋙ Φ) R G)))).symm.trans
        (congrArg (fun m ↦ m ≫ Sheaf.moduleSMulHom
            (pullbackRingSheaf J Φ (pullbackRingSheaf K Ψ R))
            ((SheafOfModules.restrictScalars
              (pullbackRingSheafCompIso J K Φ Ψ R).hom).obj (pullbackModuleObj J (Ψ ⋙ Φ) R G)))
          (Limits.prod.map_id_id
            (X := Sheaf.ringSheaf (pullbackRingSheaf J Φ (pullbackRingSheaf K Ψ R)))
            (Y := Φ.obj (Ψ.obj (Sheaf.moduleSheaf R G)))).symm))⟩

/-- The comparison of iterated inverse images of a sheaf of modules is the identity on
underlying sheaves of sets. -/
@[simp]
lemma moduleSheafFunctor_map_pullbackModuleCompHom :
    (Sheaf.moduleSheafFunctor (pullbackRingSheaf J Φ (pullbackRingSheaf K Ψ R))).map
        (pullbackModuleCompHom J K Φ Ψ R G) =
      𝟙 (Φ.obj (Ψ.obj (Sheaf.moduleSheaf R G))) := rfl

/-- The comparison of iterated inverse images of a sheaf of modules is an isomorphism. -/
theorem isIso_pullbackModuleCompHom : IsIso (pullbackModuleCompHom J K Φ Ψ R G) := by
  have h : IsIso ((Sheaf.moduleSheafFunctor
      (pullbackRingSheaf J Φ (pullbackRingSheaf K Ψ R))).map
      (pullbackModuleCompHom J K Φ Ψ R G)) := by
    rw [moduleSheafFunctor_map_pullbackModuleCompHom]
    exact IsIso.id _
  exact isIso_of_reflects_iso (pullbackModuleCompHom J K Φ Ψ R G)
    (Sheaf.moduleSheafFunctor (pullbackRingSheaf J Φ (pullbackRingSheaf K Ψ R)))

/-- The comparison of the iterated inverse image of a sheaf of modules with the inverse image
along the composite, as an isomorphism. -/
noncomputable def pullbackModuleCompObjIso :
    pullbackModuleObj J Φ (pullbackRingSheaf K Ψ R) (pullbackModuleObj K Ψ R G) ≅
      (SheafOfModules.restrictScalars (pullbackRingSheafCompIso J K Φ Ψ R).hom).obj
        (pullbackModuleObj J (Ψ ⋙ Φ) R G) := by
  have := isIso_pullbackModuleCompHom J K Φ Ψ R G
  exact asIso (pullbackModuleCompHom J K Φ Ψ R G)

end Module

/-- Successive inverse images of sheaves of modules are the inverse image under the composite. -/
noncomputable def pullbackModuleCompIso :
    pullbackModuleFunctor K Ψ R ⋙ pullbackModuleFunctor J Φ (pullbackRingSheaf K Ψ R) ≅
      pullbackModuleFunctor J (Ψ ⋙ Φ) R ⋙
        SheafOfModules.restrictScalars (pullbackRingSheafCompIso J K Φ Ψ R).hom :=
  NatIso.ofComponents (fun G ↦ pullbackModuleCompObjIso J K Φ Ψ R G)
    (fun {_G _G'} _φ ↦ hom_ext_moduleSheafFunctor
      ((((Sheaf.moduleSheafFunctor (pullbackRingSheaf J Φ (pullbackRingSheaf K Ψ R))).map_comp
            _ _).trans (Category.comp_id _)).trans
        ((Category.id_comp _).trans
          (((Sheaf.moduleSheafFunctor
            (pullbackRingSheaf J Φ (pullbackRingSheaf K Ψ R))).map_comp _ _).symm))))

end Comp

end DCAG.Sheaves.ToposPullback

end

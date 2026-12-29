/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/DirectImageRestrictScalars.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.RingedToposModules
public import Preliminaries.ModulesOnSites.Sheaf.ToposRingImageAdjunction
public import Preliminaries.Tags.StacksAttribute

/-!
# Direct image of sheaves of modules versus restriction of scalars

For a morphism of topoi `f` and a morphism `c : O' ⟶ O` of sheaves of rings on the target,
taking the direct image over `O` and restricting scalars along `c` agrees with restricting
scalars along `f⁻¹c` and then taking the direct image over `O'`. The comparison is the
identity on underlying sheaves of sets.

## Main results

* `DCAG.Sheaves.RingedToposModules.pullbackModuleObjRestrictScalarsIso`: inverse image
  commutes with restriction of scalars.
* `DCAG.Sheaves.RingedToposModules.moduleSheafFunctor_map_restrictScalars_map`: restriction of
  scalars acts on a morphism by the same morphism of underlying sheaves of sets.

## Implementation notes

The two module structures are propositionally but not definitionally equal: the pushforward's
scalar action pushes a different morphism, so `moduleSMulObj_restrictScalars` is a genuine
rewrite. The underlying-sheaf equality is therefore assembled from instantiations of abstract
`rfl` lemmas, which the kernel checks cheaply; inlining it at the concrete instance exceeds
the kernel's budget.
-/

@[expose] public section
open CategoryTheory Limits Functor Opposite

/-! ## Direct image of sheaves of modules versus restriction of scalars -/

namespace DCAG.Sheaves.RingedToposModules

open CategoryTheory Limits Functor Opposite
open CategoryTheory.Functor CategoryTheory.Sheaf
open DCAG.Sheaves.ToposPullback DCAG.Sheaves.ToposPushforward

section PullbackRestrictScalars

universe ww ww' vv uu vv' uu'

variable {C : Type uu} [Category.{vv} C] {D : Type uu'} [Category.{vv'} D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D}
  [K.HasSheafCompose (forget RingCat.{ww'})]

/-- Restricting scalars twice is restricting scalars along the composite. -/
lemma restrictScalars_comp {R₁ R₂ R₃ : Sheaf J RingCat.{ww}} (a : R₁ ⟶ R₂) (b : R₂ ⟶ R₃) :
    SheafOfModules.restrictScalars.{ww} b ⋙ SheafOfModules.restrictScalars.{ww} a =
      SheafOfModules.restrictScalars.{ww} (a ≫ b) := rfl

variable [J.HasSheafCompose (forget AddCommGrpCat.{ww})]
  [K.HasSheafCompose (forget AddCommGrpCat.{ww'})]

variable [J.HasSheafCompose (forget RingCat.{ww})]
  (J) (Φ : Sheaf K (Type ww') ⥤ Sheaf J (Type ww)) [PreservesFiniteProducts Φ]
  {S S' : Sheaf K RingCat.{ww'}} (α : S' ⟶ S) (G : SheafOfModules.{ww'} S)

/-- The identity of the underlying sheaf of sets, read as a morphism from the inverse image of
`G` with its scalars restricted along the inverse image of `α` to the inverse image of `G`
with its scalars restricted along `α`. -/
noncomputable def pullbackModuleObjRestrictScalarsHom :
    (SheafOfModules.restrictScalars (pullbackRingSheafMap J Φ α)).obj (pullbackModuleObj J Φ S G) ⟶
      pullbackModuleObj J Φ S' ((SheafOfModules.restrictScalars α).obj G) := by
  refine ofSheafHom (𝟙 _) ?_ ?_
  · intro X x y
    rfl
  · intro X r x
    exact (moduleSMulObj_restrictScalars α G (Φ ⋙ sectionsFunctor J X) r x).symm

/-- The identity of the underlying sheaf of sets, read in the other direction. -/
noncomputable def pullbackModuleObjRestrictScalarsInv :
    pullbackModuleObj J Φ S' ((SheafOfModules.restrictScalars α).obj G) ⟶
      (SheafOfModules.restrictScalars (pullbackRingSheafMap J Φ α)).obj
        (pullbackModuleObj J Φ S G) := by
  refine ofSheafHom (𝟙 _) ?_ ?_
  · intro X x y
    rfl
  · intro X r x
    exact moduleSMulObj_restrictScalars α G (Φ ⋙ sectionsFunctor J X) r x

/-- On underlying sheaves of sets, `pullbackModuleObjRestrictScalarsHom` is the identity. -/
@[simp]
lemma moduleSheafFunctor_map_pullbackModuleObjRestrictScalarsHom :
    (Sheaf.moduleSheafFunctor (pullbackRingSheaf J Φ S')).map
      (pullbackModuleObjRestrictScalarsHom J Φ α G) = 𝟙 _ := rfl

/-- On underlying sheaves of sets, `pullbackModuleObjRestrictScalarsInv` is the identity. -/
@[simp]
lemma moduleSheafFunctor_map_pullbackModuleObjRestrictScalarsInv :
    (Sheaf.moduleSheafFunctor (pullbackRingSheaf J Φ S')).map
      (pullbackModuleObjRestrictScalarsInv J Φ α G) = 𝟙 _ := rfl

/-- **Inverse image commutes with restriction of scalars.** Restricting the scalars of the
inverse image of `G` along the inverse image of `α : S' ⟶ S` gives the inverse image of `G`
whose scalars were restricted along `α`, by an isomorphism which is the identity on underlying
sheaves of sets. -/
noncomputable def pullbackModuleObjRestrictScalarsIso :
    (SheafOfModules.restrictScalars (pullbackRingSheafMap J Φ α)).obj (pullbackModuleObj J Φ S G) ≅
      pullbackModuleObj J Φ S' ((SheafOfModules.restrictScalars α).obj G) where
  hom := pullbackModuleObjRestrictScalarsHom J Φ α G
  inv := pullbackModuleObjRestrictScalarsInv J Φ α G
  hom_inv_id := hom_ext_moduleSheafFunctor (Sheaf.hom_ext_sections fun _ _ ↦ rfl)
  inv_hom_id := hom_ext_moduleSheafFunctor (Sheaf.hom_ext_sections fun _ _ ↦ rfl)

/-- The forward morphism of `pullbackModuleObjRestrictScalarsIso` is
`pullbackModuleObjRestrictScalarsHom`. -/
@[simp]
lemma pullbackModuleObjRestrictScalarsIso_hom :
    (pullbackModuleObjRestrictScalarsIso J Φ α G).hom =
      pullbackModuleObjRestrictScalarsHom J Φ α G := rfl

/-- **Inverse image commutes with restriction of scalars**, naturally in the sheaf of
modules. -/
noncomputable def pullbackModuleFunctorRestrictScalarsIso :
    pullbackModuleFunctor J Φ S ⋙
        SheafOfModules.restrictScalars (pullbackRingSheafMap J Φ α) ≅
      SheafOfModules.restrictScalars α ⋙ pullbackModuleFunctor J Φ S' :=
  NatIso.ofComponents (fun G ↦ pullbackModuleObjRestrictScalarsIso J Φ α G)
    (fun _ ↦ hom_ext_moduleSheafFunctor (Sheaf.hom_ext_sections fun _ _ ↦ rfl))

/-- The component at `G` of the forward natural transformation of
`pullbackModuleFunctorRestrictScalarsIso` is `pullbackModuleObjRestrictScalarsHom`. -/
@[simp]
lemma pullbackModuleFunctorRestrictScalarsIso_hom_app :
    (pullbackModuleFunctorRestrictScalarsIso J Φ α).hom.app G =
      pullbackModuleObjRestrictScalarsHom J Φ α G :=
  rfl

end PullbackRestrictScalars

section DirectImageRestrictScalars

universe w w' v u v' u'

variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D}
  [J.HasSheafCompose (forget RingCat.{w})] [K.HasSheafCompose (forget RingCat.{w'})]
  [J.HasSheafCompose (forget AddCommGrpCat.{w})]
  [K.HasSheafCompose (forget AddCommGrpCat.{w'})]
  (f : MorphismOfTopoi (Sheaf J (Type w)) (Sheaf K (Type w')))
  {O O' : Sheaf K RingCat.{w'}} (c : O' ⟶ O)

omit [J.HasSheafCompose (forget RingCat.{w})] in
/-- Restriction of scalars acts on a morphism of sheaves of modules by the very same morphism
of underlying sheaves of sets. -/
lemma moduleSheafFunctor_map_restrictScalars_map {R R' : Sheaf J RingCat.{w}} (u : R ⟶ R')
    {M N : SheafOfModules.{w} R'} (k : M ⟶ N) :
    (Sheaf.moduleSheafFunctor R).map ((SheafOfModules.restrictScalars u).map k) =
      (Sheaf.moduleSheafFunctor R').map k :=
  rfl

end DirectImageRestrictScalars

end DCAG.Sheaves.RingedToposModules

end

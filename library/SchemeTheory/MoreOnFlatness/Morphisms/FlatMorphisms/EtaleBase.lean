/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Morphisms/FlatMorphisms/EtaleBase.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Preliminaries.SheavesOnSpaces.Functors.Module.PullbackComp
public import Preliminaries.SheavesOnSpaces.PullbackPseudofunctor.Basic
public import SchemeTheory.MorphismsOfSchemes.Etale.Basic
public import SchemeTheory.MorphismsOfSchemes.Flat.Module
public import SchemeTheory.MorphismsOfSchemes.FlatMorphisms.BaseChange
public import SchemeTheory.MorphismsOfSchemes.Unramified.Diagonal
public import SchemeTheory.Schemes.ResidueFieldMapFromSpec

/-!
# Flatness over an étale scheme over the base

Let $X → T → S$ be morphisms of schemes with $T → S$ étale. A quasi-coherent module on $X$ is flat
over $S$ if and only if it is flat over $T$.

## Main results

* `AlgebraicGeometry.isFlatOverAt_comp_iff_of_etale`: the equivalence at a point
* `AlgebraicGeometry.isFlatOver_comp_iff_of_etale`: the equivalence for the module

## References

* [Stacks Project, Tag 05B9](https://stacks.math.columbia.edu/tag/05B9)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory TopologicalSpace

universe u

namespace AlgebraicGeometry

open CategoryTheory.Limits RingedSpaceModuleAdjunction

variable {X T S : Scheme.{u}} (f : X ⟶ T) (g : T ⟶ S)
  (F : SheafOfModules.{u}
    ((sheafCompose (Opens.grothendieckTopology X)
      (forget₂ CommRingCat.{u} RingCat.{u})).obj X.sheaf))
  [F.IsQuasicoherent]

/-- The inverse image of a module along a section `i` of `p`, after the inverse image along `p`, is
the module. -/
private noncomputable def modulePullbackIsoOfComp {X P : Scheme.{u}} (i : X ⟶ P) (p : P ⟶ X)
    (h : i ≫ p = 𝟙 X) (F : SheafOfModules.{u} (structureSheafRing X.toRingedSpace)) :
    (modulePullback i.toLRSHom.toShHom).obj ((modulePullback p.toLRSHom.toShHom).obj F) ≅ F :=
  have hid : i.toLRSHom.toShHom ≫ p.toLRSHom.toShHom = 𝟙 _ := by
    rw [← LocallyRingedSpace.comp_toShHom, ← Scheme.Hom.comp_toLRSHom, h]
    exact LocallyRingedSpace.id_toShHom' X.toLocallyRingedSpace
  ((DCAG.PullbackPseudofunctor.modulePullbackCompIso
      p.toLRSHom.toShHom i.toLRSHom.toShHom).app F).symm ≪≫
    (eqToIso (congrArg modulePullback hid)).app F ≪≫
    (DCAG.PullbackPseudofunctor.modulePullbackIdIso _).app F

/-- Let `g` be étale. If a quasi-coherent module is flat at a point along `f ≫ g`, then it is flat
there along `f`. -/
private theorem isFlatOverAt_of_comp_of_etale [Etale g] (x : X)
    (hF : IsFlatOverAt (f ≫ g).toLRSHom.toShHom F x) : IsFlatOverAt f.toLRSHom.toShHom F x := by
  let p₁ : pullback (f ≫ g) g ⟶ X := pullback.fst (f ≫ g) g
  let p₂ : pullback (f ≫ g) g ⟶ T := pullback.snd (f ≫ g) g
  let i : X ⟶ pullback (f ≫ g) g := pullback.lift (𝟙 X) f (by simp)
  let Fm : SheafOfModules.{u} (structureSheafRing X.toRingedSpace) := F
  have : Fm.IsQuasicoherent := ‹F.IsQuasicoherent›
  have hi₁ : i ≫ p₁ = 𝟙 X := pullback.lift_fst _ _ _
  have hi₂ : i ≫ p₂ = f := pullback.lift_snd _ _ _
  have : Etale (i ≫ p₁) := hi₁ ▸ inferInstance
  have : Etale i := Etale.of_comp i p₁
  have hF' : IsFlatOverAt (f ≫ g).toLRSHom.toShHom Fm (p₁ (i x)) := by
    rwa [show p₁ (i x) = x from congrArg (fun k : X ⟶ X ↦ k x) hi₁]
  have hres := (isFlatOverAt_iff_modulePullback_isFlatOverAt i p₂ _ x (Flat.stalkMap i x)).mp
    (modulePullback_isFlatOverAt (IsPullback.of_hasPullback (f ≫ g) g) Fm (i x) hF')
  rw [isFlatOverAt_iff_of_moduleIso (i ≫ p₂).toLRSHom.toShHom
    (modulePullbackIsoOfComp i p₁ hi₁ Fm) x] at hres
  rwa [hi₂] at hres

/-- Let `T ⟶ S` be étale. A quasi-coherent module on a scheme over `T` is flat over `S` at a point
if and only if it is flat over `T` there. -/
@[stacks 05B9 "pointwise statement"]
theorem isFlatOverAt_comp_iff_of_etale [Etale g] (x : X) :
    AlgebraicGeometry.IsFlatOverAt (f ≫ g).toLRSHom.toShHom F x ↔
      AlgebraicGeometry.IsFlatOverAt f.toLRSHom.toShHom F x :=
  ⟨isFlatOverAt_of_comp_of_etale f g F x, fun hF ↦
    IsFlatOverAt.comp f.toLRSHom.toShHom g.toLRSHom.toShHom F x hF (Flat.stalkMap g (f x))⟩

/-- Let `T ⟶ S` be étale. A quasi-coherent module on a scheme over `T` is flat over `S` if and only
if it is flat over `T`. -/
@[stacks 05B9 "global statement"]
theorem isFlatOver_comp_iff_of_etale [Etale g] :
    AlgebraicGeometry.IsFlatOver (f ≫ g).toLRSHom.toShHom F ↔
      AlgebraicGeometry.IsFlatOver f.toLRSHom.toShHom F :=
  forall_congr' fun x ↦ isFlatOverAt_comp_iff_of_etale f g F x

end AlgebraicGeometry

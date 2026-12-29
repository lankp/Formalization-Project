/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Flatness/Devissage/FlatnessTransfer.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.CohomologyOfSchemes.AffinePushforward.Basic
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.AlgebraicGeometry.Modules.Tilde
public import Mathlib.AlgebraicGeometry.Stalk
public import Mathlib.RingTheory.FiniteType
public import Preliminaries.Tags.StacksAttribute
public import Preliminaries.SheavesOfModules.AmplePowers.ModuleStalk
public import SchemeTheory.Descent.Finiteness.PushforwardFinite
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import SchemeTheory.LocalCohomology.CoherentPushforwardCriteria.ClosedImmersionCoherence
public import Mathlib.Algebra.Algebra.Basic
public import SchemeTheory.CohomologyOfSchemes.AffineCohomologyVanishing.Basic
public import SchemeTheory.CohomologyOfSchemes.CoherenceCriteria.Basic
public import SchemeTheory.CohomologyOfSchemes.PushforwardCoherent
public import SchemeTheory.MoreOnMorphisms.Flatness.EtaleNeighborhood
public import SchemeTheory.PropertiesOfSchemes.Stalk
public import SchemeTheory.MoreOnMorphisms.FiniteSingletonFibre
public import SchemeTheory.MorphismsOfSchemes.FlatMorphisms.PullbackFlatness
public import SchemeTheory.Schemes.Pullback.StalkFromSpecStalk
public import Preliminaries.SheavesOfModules.RingedSpace.Flat
public import Preliminaries.SheavesOnSpaces.ClosedImmersion.Pushforward
public import Preliminaries.SheavesOfModules.FiniteType
public import Preliminaries.SheavesOfModules.Quasicoherent
public import SchemeTheory.MoreOnFlatness.Devissage.ElementaryDevissage
public import SchemeTheory.MoreOnFlatness.PureModules.FlatLocus
public import SchemeTheory.MoreOnMorphisms.FlatLocus
public import SchemeTheory.MorphismsOfSchemes.Flat.AffinePushforward
public import SchemeTheory.MoreOnFlatness.Morphisms.FlatMorphisms.EtaleBase

/-!
# Flatness along an elementary dévissage

Let `D` be an elementary dévissage of a finite-type quasi-coherent module `F` along `f : X ⟶ S`
at a point `x` (Stacks 057S, `AlgebraicGeometry.ElementaryDevissage`): étale neighbourhoods `U`
of `(X, x)` and `V` of `(S, f x)`, a finitely presented closed immersion `i : Z ⟶ U` carrying a
module `G` with `i_* G ≅ g^* F`, and a factorisation of `Z ⟶ V` as a finite `π : Z ⟶ Y` followed
by a smooth `h : Y ⟶ V`.

This file proves Stacks 057U: the three modules `F`, `G` and `π_* G` are flat over the base —
near their distinguished points, and on their stalks at those points — simultaneously.

## Implementation notes

The source states (1) ⇔ (2) ⇔ (3) and (a) ⇔ (b) ⇔ (c) as two three-way equivalences. Each is
recorded here as a pair of two-way equivalences through the middle condition, which is where the
proof factors: the step from `F` to `G` is étale descent of flatness (Stacks 02JZ) followed by
the closed immersion, and the step from `G` to `π_* G` is the finite morphism `π` with its
singleton fibre.

Flatness over `S` and over the étale neighbourhood `V` are interchanged throughout by Stacks
05B9, `AlgebraicGeometry.isFlatOverAt_comp_iff_of_etale`. The comparison of a module with its
direct image along a finite morphism is Stacks 0FLM globally and Stacks 05B8 on stalks; both are
applied to the restriction of the morphism over an open of the target, which is identified with
the restriction of the direct image by
`DCAG.AlgebraicGeometry.AffinePushforward.restrictPushforwardIso`.

## References

* [Stacks Project, Tag 057U](https://stacks.math.columbia.edu/tag/057U)
* [Stacks Project, Tag 057S](https://stacks.math.columbia.edu/tag/057S)
* [Stacks Project, Tag 05B8](https://stacks.math.columbia.edu/tag/05B8)
* [Stacks Project, Tag 0FLM](https://stacks.math.columbia.edu/tag/0FLM)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

namespace AlgebraicGeometry

/-- **Flatness over the base at a point transfers across a finite morphism with a singleton
fibre.** For `i : X ⟶ Y` finite whose fibre over `i x` is `{x}` and `p : Y ⟶ S` with
`i ≫ p = f`, a quasi-coherent module `F` is flat over `S` at `x` exactly when its direct image
`i_* F` is flat over `S` at `i x`.

The two stalks are isomorphic as `𝒪_{Y,i x}`-modules by Stacks 05B8, and the action of
`𝒪_{S,p (i x)}` on each factors through that of `𝒪_{Y,i x}`, so the two flatness statements are
the same by `Module.Flat.equiv_iff`. -/
theorem isFlatOverAt_pushforward_iff {X Y S : Scheme.{u}} (i : X ⟶ Y) (p : Y ⟶ S)
    (f : X ⟶ S) (hcomp : i ≫ p = f) [IsFinite i] (F : X.Modules) [F.IsQuasicoherent] (x : X)
    (hfiber : i ⁻¹' ({i x} : Set Y) = {x}) :
    IsFlatOverAt f.toLRSHom.toShHom F x ↔
      IsFlatOverAt p.toLRSHom.toShHom ((Scheme.Modules.pushforward i).obj F) (i x) := by
  obtain ⟨e⟩ := stalk_isomorphic_pushforward_of_finite_singleton_fiber i x hfiber F
  let Mx := TopCat.Presheaf.stalk F.val.presheaf x
  let My := TopCat.Presheaf.stalk ((Scheme.Modules.pushforward i).obj F).val.presheaf (i x)
  rw [← hcomp]
  let R := S.presheaf.stalk (p (i x))
  let A := Y.presheaf.stalk (i x)
  let α := (p.stalkMap (i x)).hom
  let β := (i.stalkMap x).hom
  let : Algebra R A := α.toAlgebra
  let : Module (X.presheaf.stalk x) Mx :=
    PresheafOfModules.instModuleCarrierStalkCommRingCatCarrierAbPresheafOpensCarrier
      (R := X.presheaf) F.val x
  let : Module A Mx := Module.compHom _ β
  let : Module (Y.presheaf.stalk (i x)) My :=
    PresheafOfModules.instModuleCarrierStalkCommRingCatCarrierAbPresheafOpensCarrier
      (R := Y.presheaf) ((Scheme.Modules.pushforward i).obj F).val (i x)
  let : Module R Mx := Module.compHom _ ((i ≫ p).stalkMap x).hom
  let : Module R My := Module.compHom _ α
  have : IsScalarTower R A Mx := IsScalarTower.of_algebraMap_smul fun r z => by
    change β (α r) • z = ((i ≫ p).stalkMap x).hom r • z
    rw [Scheme.Hom.stalkMap_comp]
    rfl
  have : IsScalarTower R A My := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  have : LinearMap.CompatibleSMul Mx My R A := ⟨fun g r z => by
    rw [← IsScalarTower.algebraMap_smul (R := R) (A := A) (M := My) r (g z),
      ← IsScalarTower.algebraMap_smul (R := R) (A := A) (M := Mx) r z]
    exact g.map_smul _ _⟩
  change Module.Flat R Mx ↔ Module.Flat R My
  exact Module.Flat.equiv_iff (e.toLinearEquiv.restrictScalars R)

end AlgebraicGeometry

end

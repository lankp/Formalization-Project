/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Functors/Module/RingedSpace.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree
public import Mathlib.Algebra.Category.Ring.Limits
public import Mathlib.CategoryTheory.Adjunction.Additive
public import Mathlib.CategoryTheory.Limits.Shapes.Countable
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.Geometry.RingedSpace.Basic
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Pushforward and pullback of sheaves of modules on ringed spaces

Let `f : X ⟶ Y` be a morphism of ringed spaces.

## Main definitions

* `structureSheafRing`: the structure sheaf of `X`, as a sheaf of rings.
* `RingedSpaceModuleAdjunction.structureSheafHom`: the morphism `𝒪_Y ⟶ f_* 𝒪_X`.
* `RingedSpaceModuleAdjunction.modulePushforward`, `RingedSpaceModuleAdjunction.modulePullback`:
  the functors `f_*` and `f^*` on sheaves of modules.
* `RingedSpaceModuleAdjunction.modulePullbackPushforwardAdjunction`: `f^*` is left adjoint to `f_*`.
* `RingedSpaceModuleAdjunction.modulePullbackObjUnitIso`: `f^* 𝒪_Y ≅ 𝒪_X`.

## References

* [Stacks Project, Tag 0096](https://stacks.math.columbia.edu/tag/0096)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Functor

universe u

/-- The structure sheaf of a ringed space, as a sheaf of rings. -/
@[instance_reducible,
  ega "0 4.1.1"]
noncomputable def structureSheafRing (X : RingedSpace.{u, u}) :
    Sheaf (Opens.grothendieckTopology X.carrier) RingCat.{u} :=
  ⟨(⟨X.presheaf, X.IsSheaf⟩ :
      Sheaf (Opens.grothendieckTopology X.carrier) CommRingCat.{u}).obj ⋙
        forget₂ CommRingCat RingCat,
    (Presheaf.isSheaf_iff_isSheaf_comp _ X.presheaf (forget₂ CommRingCat RingCat)).mp X.IsSheaf⟩

namespace RingedSpaceModuleAdjunction

/-- The category of sheaves of modules on a ringed space. It is an abbreviation, so that it has the
instances of `SheafOfModules`. -/
@[ega "0 4.1.3" "special case",
  sga "2 I 1.7" "partial",
  sga "4 II 6.3.2" "special case",
  sga "4 II 6.7" "special case",
  sga "4 IV 11.1.2" "special case",
  sga "4 V 3.5" "special case",
  sga "4 V 6.13" "special case",
  sga "6 I 4.8" "partial",
  sga "6 II 2.0" "Mod for a ringed space",
  sga "6 II 2.3.2" "Mod(S), special case",
  sga "6 III 5.1" "special case"]
noncomputable abbrev ModuleSheaves (X : RingedSpace.{u, u}) :=
  SheafOfModules.{u} (structureSheafRing X)

section
variable {X Y : RingedSpace.{u, u}} (f : X ⟶ Y)

/-- The functor `V ↦ f⁻¹(V)` on open subsets. It is an abbreviation, so that it has the instances of
`Opens.map`. -/
@[sga "4 III 1.9.1" "special case"]
noncomputable abbrev opensMap : Opens Y.carrier ⥤ Opens X.carrier :=
  Opens.map f.hom.base

/-- The functor `V ↦ f⁻¹(V)` is continuous. -/
@[sga "4 III 1.9.1" "continuity of f^{-1}", sga "4 IV 4.1.1" "partial"]
instance opensMap_isContinuous :
    (opensMap f).IsContinuous (Opens.grothendieckTopology Y.carrier)
      (Opens.grothendieckTopology X.carrier) :=
  instIsContinuousOpensCarrierMapGrothendieckTopology _

/-- The morphism `𝒪_Y ⟶ f_* 𝒪_X` of sheaves of rings given by `f`. -/
noncomputable def structureSheafHom : structureSheafRing Y ⟶
    ((opensMap f).sheafPushforwardContinuous RingCat.{u}
        (Opens.grothendieckTopology Y.carrier)
        (Opens.grothendieckTopology X.carrier)).obj (structureSheafRing X) :=
  ObjectProperty.homMk (whiskerRight f.hom.c (forget₂ CommRingCat RingCat))

/-- The pushforward `f_*` of sheaves of modules, with `(f_* F)(V) = F(f⁻¹(V))`. -/
@[stacks 0095 "(1)",
  stacks 0096,
  ega "0 4.2.1" "Ψ_* functor",
  sga "4 Vbis 1.3.6" "ringed spaces, φ_*",
  ega "0 12.2.1",
  ega "II 1.1.1" "partial",
  sga "3 VIIA 1.1" "more general",
  sga "4 IV 11.2.2" "special case",
  sga "4 IV 13.2.1" "special case",
  sga "4 V 5.0" "special case"]
noncomputable def modulePushforward :
    SheafOfModules.{u} (structureSheafRing X) ⥤ SheafOfModules.{u} (structureSheafRing Y) :=
  SheafOfModules.pushforward (structureSheafHom f)

end

/-- The functor `f_*` is additive. -/
instance modulePushforward_additive {X Y : RingedSpace.{u, u}} (f : X ⟶ Y) :
    (modulePushforward f).Additive where
  map_add := rfl

/-- The functor `f_*` has a left adjoint. -/
@[ega "0 4.4.3" "partial", sga "4 Vbis 1.3.6" "partial", sga "6 VI 2.3.1" "partial"]
instance pushforward_structureSheafHom_isRightAdjoint {X Y : RingedSpace.{u, u}} (f : X ⟶ Y) :
    (SheafOfModules.pushforward.{u} (structureSheafHom f)).IsRightAdjoint :=
  haveI : (PresheafOfModules.pushforward.{u} (structureSheafHom f).hom).IsRightAdjoint :=
    PresheafOfModules.instIsRightAdjointPushforward _
  SheafOfModules.instIsRightAdjointPushforward (structureSheafHom f)

/-- The functor `f_*` has a left adjoint. -/
@[ega "0 4.2.1" "more general", sga "4 Vbis 1.3.6" "partial", sga "6 VI 2.3.1" "partial"]
theorem modulePushforward_isRightAdjoint {X Y : RingedSpace.{u, u}} (f : X ⟶ Y) :
    (modulePushforward f).IsRightAdjoint :=
  pushforward_structureSheafHom_isRightAdjoint f

/-- The pullback `f^*` of sheaves of modules, the left adjoint of `f_*`. -/
@[stacks 0096,
  sga "4 IV 13.2.2" "ringed space, comm O",
  sga "4 IV 13.2" "u^* for ringed spaces",
  sga "4 Vbis 1.3.6" "ringed spaces, φ^*",
  sga "4 XVII 4.1" "ringed spaces",
  ega "0 4.3.1",
  ega "I 9.1.8" "more general",
  ega "III 1.4.15" "partial",
  ega "III 4.7.1" "more general",
  ega "IV 2.1.4" "more general",
  ega "IV 2.5.1",
  ega "IV 9.4.1" "more general",
  sga "3 I 4.6.1" "more general",
  sga "3 III 0.1.4" "more general",
  sga "6 IV 2.6" "special case",
  sga "6 VI 2.3.1" "more general"]
noncomputable def modulePullback {X Y : RingedSpace.{u, u}} (f : X ⟶ Y) :
    SheafOfModules.{u} (structureSheafRing Y) ⥤ SheafOfModules.{u} (structureSheafRing X) :=
  letI : (SheafOfModules.pushforward (structureSheafHom f)).IsRightAdjoint :=
    modulePushforward_isRightAdjoint f
  SheafOfModules.pullback (structureSheafHom f)

/-- The adjunction between `f^*` and `f_*`. -/
@[stacks 0096,
  sga "4 IV 13.4" "a), ringed spaces",
  sga "4 Vbis 1.3.6" "ringed spaces",
  ega "0 4.4.3" "partial",
  ega "III 7.7.9" "more general",
  sga "3 I 4.6.4" "more general",
  sga "4 IV 14.2" "special case",
  sga "6 VI 2.3.1" "more general"]
noncomputable def modulePullbackPushforwardAdjunction {X Y : RingedSpace.{u, u}} (f : X ⟶ Y) :
    modulePullback f ⊣ modulePushforward f :=
  letI : (SheafOfModules.pushforward (structureSheafHom f)).IsRightAdjoint :=
    modulePushforward_isRightAdjoint f
  SheafOfModules.pullbackPushforwardAdjunction (structureSheafHom f)

/-- The functor `f^*` is additive. -/
noncomputable instance modulePullback_additive {X Y : RingedSpace.{u, u}} (f : X ⟶ Y) :
    (modulePullback f).Additive :=
  (modulePullbackPushforwardAdjunction f).left_adjoint_additive

/-- The bijection `Hom(f^* G, F) ≃ Hom(G, f_* F)`. -/
@[stacks 0096,
  sga "4 IV 13.4" "a), ringed spaces",
  sga "4 Vbis 1.3.6" "ringed spaces",
  ega "0 4.4.3" "partial",
  ega "III 7.7.9" "more general",
  sga "3 I 4.6.4" "more general",
  sga "3 VIB 11.4" "(†)",
  sga "6 VI 2.3.1" "partial"]
noncomputable def homEquiv {X Y : RingedSpace.{u, u}} (f : X ⟶ Y)
    (F : SheafOfModules.{u} (structureSheafRing X))
    (G : SheafOfModules.{u} (structureSheafRing Y)) :
    ((modulePullback f).obj G ⟶ F) ≃ (G ⟶ (modulePushforward f).obj F) :=
  (modulePullbackPushforwardAdjunction f).homEquiv G F

/-- The isomorphism `f^* 𝒪_Y ≅ 𝒪_X`. -/
noncomputable def modulePullbackObjUnitIso {X Y : RingedSpace.{u, u}} (f : X ⟶ Y) :
    (modulePullback f).obj (SheafOfModules.unit (structureSheafRing Y)) ≅
      SheafOfModules.unit (structureSheafRing X) :=
  haveI : (opensMap f).Final := CategoryTheory.final_of_representablyFlat _
  (asIso (SheafOfModules.pullbackObjUnitToUnit.{u} (structureSheafHom f)) :
    (SheafOfModules.pullback (structureSheafHom f)).obj
      (SheafOfModules.unit (structureSheafRing Y)) ≅
      SheafOfModules.unit (structureSheafRing X))

/-- The isomorphism `f^* (𝒪_Y^{(I)}) ≅ 𝒪_X^{(I)}`. -/
noncomputable def modulePullbackObjFreeIso {X Y : RingedSpace.{u, u}} (f : X ⟶ Y)
    (I : Type u) :
    (modulePullback f).obj (SheafOfModules.free I) ≅ SheafOfModules.free I :=
  haveI : (opensMap f).Final := CategoryTheory.final_of_representablyFlat _
  (SheafOfModules.pullbackObjFreeIso.{u} (structureSheafHom f) I :
    (SheafOfModules.pullback (structureSheafHom f)).obj (SheafOfModules.free I) ≅
      SheafOfModules.free I)

/-- If open subsets `V i` cover `Y`, then the `f⁻¹(V i)` cover `X`. -/
lemma coversTop_preimage {X Y : RingedSpace.{u, u}} (f : X ⟶ Y) {I : Type u}
    (V : I → Opens (Y : TopCat)) (hV : (Opens.grothendieckTopology (Y : TopCat)).CoversTop V) :
    (Opens.grothendieckTopology (X : TopCat)).CoversTop
      (fun i : ULift I ↦ (Opens.map f.hom.base).obj (V i.down)) := by
  apply (Opens.coversTop_iff (X : Type u) (fun i : ULift I ↦
    (Opens.map f.hom.base).obj (V i.down))).2
  have hcover : TopologicalSpace.IsOpenCover V := (Opens.coversTop_iff (Y : Type u) V).1 hV
  change iSup (fun i : ULift I ↦ (Opens.map f.hom.base).obj (V i.down)) = ⊤
  ext x
  simp only [Opens.coe_iSup, Set.mem_iUnion, Opens.coe_top, Set.mem_univ, iff_true]
  obtain ⟨i, hi⟩ := hcover.exists_mem (f.hom.base x)
  exact ⟨ULift.up i, by simpa [Opens.map] using hi⟩

end RingedSpaceModuleAdjunction

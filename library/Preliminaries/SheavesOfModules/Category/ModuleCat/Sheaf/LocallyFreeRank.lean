/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/LocallyFreeRank.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Combinatorics.Enumerative.DyckWord
public import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
public import Mathlib.Data.NNRat.Floor
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Geometry.Euclidean.Altitude
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.Height.Projectivization
public import Mathlib.NumberTheory.LucasLehmer
public import Mathlib.NumberTheory.SelbergSieve
public import Mathlib.RingTheory.Radical.NatInt
public import Mathlib.Tactic.Echelon.Zsqrtd
public import Mathlib.Tactic.NormNum.Irrational
public import Mathlib.Tactic.NormNum.IsCoprime
public import Mathlib.Tactic.NormNum.IsSquare
public import Mathlib.Tactic.NormNum.LegendreSymbol
public import Mathlib.Tactic.NormNum.ModEq
public import Mathlib.Tactic.NormNum.NatFib
public import Mathlib.Tactic.NormNum.NatLog
public import Mathlib.Tactic.NormNum.NatSqrt
public import Mathlib.Tactic.NormNum.Ordinal
public import Mathlib.Tactic.NormNum.Parity
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.NormNum.RealSqrt
public import Mathlib.Algebra.Category.ModuleCat.Stalk
public import Mathlib.Algebra.Category.ModuleCat.Products
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Free
public import Mathlib.Geometry.RingedSpace.Stalks
public import Mathlib.Topology.Sheaves.Module
public import Preliminaries.SheavesOfModules.Colimits
import Preliminaries.Tags.EgaSgaAttribute
public import Preliminaries.Tags.StacksAttribute

/-!
# The rank of a locally free sheaf of modules

## Main definitions

* `LocallyFreeRank.restrictRing`: the restriction of a sheaf of rings to `U`.
* `LocallyFreeRank.restrictMod`: the restriction of a sheaf of modules to `U`.
* `LocallyFreeRank.Trivialization`: an isomorphism of `F|_U` with a free module.
* `LocallyFreeRank.IsLocallyFree`: a sheaf of modules is free near every point.
* `LocallyFreeRank.stalkLMap`: the linear map on stalks of a morphism of presheaves of modules.
* `LocallyFreeRank.stalkLEquivOfIso`: the isomorphism on stalks of an isomorphism of presheaves of
  modules.
* `LocallyFreeRank.unitStalkLEquiv`: the stalk of the presheaf of rings `R` as a module is the stalk
  of `R`.

## Main results

* `LocallyFreeRank.exists_locallyConstant_rank`: Let the stalks of `𝒪` be nonzero and `F` locally
  free. Then there is a locally constant function with value the rank of every trivialization at its
  points.

## References

* [Stacks Project, Tag 01C9](https://stacks.math.columbia.edu/tag/01C9)
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry TopologicalSpace CategoryTheory.Limits

universe u

namespace LocallyFreeRank

/-- The functor from the open subsets of `U` to those of `X`. -/
noncomputable def inclF (X : TopCat.{u}) (U : Opens X) : Opens U ⥤ Opens X :=
  IsOpenMap.functor (f := U.inclusion') (U.isOpenEmbedding'.isOpenMap)

/-- The functor `inclF X U` is full. -/
instance instFull (X : TopCat.{u}) (U : Opens X) : (inclF X U).Full where
  map_surjective {V₁ V₂} f := by
    refine ⟨homOfLE ?_, Subsingleton.elim _ _⟩
    intro x hx
    have hmem : (x : X) ∈ ((inclF X U).obj V₂ : Opens X) := leOfHom f ⟨x, hx, rfl⟩
    obtain ⟨y, hy, hyeq⟩ := hmem
    rwa [Subtype.val_injective hyeq] at hy

/-- An open subset of an image under `inclF X U` is an image. -/
noncomputable def downClosed (X : TopCat.{u}) (U : Opens X) :
    {c : Opens U} → {d : Opens X} → (d ⟶ (inclF X U).obj c) →
      (c' : Opens U) × ((inclF X U).obj c' ≅ d) :=
  fun {c} {d} f ↦ by
    have hdU : (d : Set X) ⊆ (U : Set X) := fun x hx ↦ by
      obtain ⟨y, _, rfl⟩ := leOfHom f hx; exact y.2
    refine ⟨⟨Subtype.val ⁻¹' (d : Set X), d.2.preimage continuous_subtype_val⟩, eqToIso ?_⟩
    apply Opens.ext; ext x
    simp only [inclF, IsOpenMap.functor]
    exact ⟨fun ⟨y, hy, h⟩ ↦ h ▸ hy, fun hx ↦ ⟨⟨x, hdU hx⟩, hx, rfl⟩⟩

/-- The functor `inclF X U` preserves coverings. -/
lemma instCoverPreserving (X : TopCat.{u}) (U : Opens X) :
    CoverPreserving (Opens.grothendieckTopology U) (Opens.grothendieckTopology X) (inclF X U) := by
  constructor
  intro V S hS x hx
  obtain ⟨y, hyV, rfl⟩ := hx
  obtain ⟨W, f, hf, hyW⟩ := hS y hyV
  exact ⟨(inclF X U).obj W, (inclF X U).map f,
    Sieve.image_mem_functorPushforward (inclF X U) S hf, ⟨y, hyW, rfl⟩⟩

/-- The functor `inclF X U` is continuous. -/
@[sga "4 III 1.9.2", sga "4 III 2.7" "continuity of Φ"]
instance instContinuous (X : TopCat.{u}) (U : Opens X) :
    (inclF X U).IsContinuous (Opens.grothendieckTopology U) (Opens.grothendieckTopology X) :=
  Functor.isContinuous_of_coverPreserving
    (compatiblePreservingOfDownwardsClosed _ _ (downClosed X U)) (instCoverPreserving X U)

/-- The restriction of a sheaf of rings to `U`. -/
@[ega "IV 21.13.3"]
noncomputable def restrictRing (X : TopCat.{u}) (U : Opens X)
    (R : Sheaf (Opens.grothendieckTopology X) RingCat.{u}) :
    Sheaf (Opens.grothendieckTopology U) RingCat.{u} :=
  ((inclF X U).sheafPushforwardContinuous RingCat.{u}
    (Opens.grothendieckTopology U) (Opens.grothendieckTopology X)).obj R

/-- The restriction of a sheaf of modules to `U`. -/
@[ega "0 3.1.5", ega "IV 21.13.3"]
noncomputable def restrictMod (X : TopCat.{u}) (U : Opens X)
    (R : Sheaf (Opens.grothendieckTopology X) RingCat.{u})
    (F : SheafOfModules.{u} R) :
    SheafOfModules.{u} (restrictRing X U R) :=
  (SheafOfModules.pushforward
    (J := Opens.grothendieckTopology U) (K := Opens.grothendieckTopology X)
    (F := inclF X U) (𝟙 (restrictRing X U R))).obj F

/-- The restriction to the open sets over `U` is `restrictMod`. -/
noncomputable def restrictModIsoOver (X : TopCat.{u}) (U : Opens X)
    (R : Sheaf (Opens.grothendieckTopology X) RingCat.{u}) (F : SheafOfModules.{u} R) :
    (U.sheafOfModulesEquivOver R).functor.obj (F.over U) ≅ restrictMod X U R F :=
  Iso.refl _

/-- An isomorphism of `F|_U` with a free module. -/
structure Trivialization (X : TopCat.{u})
    (R : Sheaf (Opens.grothendieckTopology X) RingCat.{u})
    (F : SheafOfModules.{u} R) (U : Opens X) where
  /-- The index set of the free sheaf. -/
  ι : Type u
  /-- The trivialising isomorphism `F|_U ≅ ⊕_{i ∈ ι} O_X|_U` of sheaves of modules over the
  restricted structure sheaf `O_X|_U`. -/
  iso : restrictMod X U R F ≅ SheafOfModules.free.{u} ι

/-- A sheaf of modules is free near every point. -/
@[ega "0 5.4.1", ega "II 6.5.1" "(I)"]
def IsLocallyFree (X : TopCat.{u})
    (R : Sheaf (Opens.grothendieckTopology X) RingCat.{u})
    (F : SheafOfModules.{u} R) : Prop :=
  ∀ x : X, ∃ U : Opens X, x ∈ U ∧ Nonempty (Trivialization X R F U)

/-- The cardinality of the index set of a trivialization. -/
noncomputable def Trivialization.rank {X : TopCat.{u}}
    {R : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}
    {F : SheafOfModules.{u} R} {U : Opens X}
    (t : Trivialization X R F U) : Cardinal.{u} :=
  Cardinal.mk t.ι

/-- A sheaf of commutative rings as a sheaf of rings. -/
noncomputable def toRingSheaf (X : TopCat.{u})
    (O : Sheaf (Opens.grothendieckTopology X) CommRingCat.{u}) :
    Sheaf (Opens.grothendieckTopology X) RingCat.{u} :=
  (sheafCompose _ (forget₂ CommRingCat.{u} RingCat.{u})).obj O

/-- The stalks of the structure sheaf are not zero. -/
def StalksNontrivial (X : TopCat.{u})
    (O : Sheaf (Opens.grothendieckTopology X) CommRingCat.{u}) : Prop :=
  ∀ x : X, Nontrivial (ToType (TopCat.Presheaf.stalk (X := X) O.obj x))

/-- The linear map on stalks of a morphism of presheaves of modules. -/
noncomputable def stalkLMap {X : TopCat.{u}} {R : TopCat.Presheaf RingCat.{u} X}
    {M N : PresheafOfModules.{u} R} (f : M ⟶ N) (x : X) :
    ToType (TopCat.Presheaf.stalk M.presheaf x) →ₗ[ToType (R.stalk x)]
      ToType (TopCat.Presheaf.stalk N.presheaf x) where
  toFun := (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map ((PresheafOfModules.toPresheaf
      R).map f)
  map_add' a b := map_add _ a b
  map_smul' := AlgebraicGeometry.SheafOfModules.stalkFunctor_map_smul f x

/-- The isomorphism on stalks of an isomorphism of presheaves of modules. -/
noncomputable def stalkLEquivOfIso {X : TopCat.{u}} {R : TopCat.Presheaf RingCat.{u} X}
    {M N : PresheafOfModules.{u} R} (e : M ≅ N) (x : X) :
    ToType (TopCat.Presheaf.stalk M.presheaf x) ≃ₗ[ToType (R.stalk x)]
      ToType (TopCat.Presheaf.stalk N.presheaf x) := by
  set EE := (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).mapIso
      ((PresheafOfModules.toPresheaf R).mapIso e) with hEE
  refine LinearEquiv.ofLinearMap (stalkLMap e.hom x) (stalkLMap e.inv x) ?_ ?_
  · ext z
    change (ConcreteCategory.hom EE.hom) ((ConcreteCategory.hom EE.inv) z) = z
    exact EE.inv_hom_id_apply z
  · ext z
    change (ConcreteCategory.hom EE.inv) ((ConcreteCategory.hom EE.hom) z) = z
    exact EE.hom_inv_id_apply z

/-- The structure of `𝒪_x`-module on the stalk of `F`. -/
noncomputable instance instModuleStalkF
    (X : TopCat.{u}) (O : Sheaf (Opens.grothendieckTopology X) CommRingCat.{u})
    (F : SheafOfModules.{u} (toRingSheaf X O)) (x : X) :
    Module (ToType (TopCat.Presheaf.stalk O.obj x))
      (ToType (TopCat.Presheaf.stalk F.val.presheaf x)) :=
  PresheafOfModules.instModuleCarrierStalkCommRingCatCarrierAbPresheafOpensCarrier F.val x

/-- The stalk of the restriction of `𝒪` to `U` at `x`. -/
noncomputable abbrev restrictStalkRing
    (X : TopCat.{u}) (O : Sheaf (Opens.grothendieckTopology X) CommRingCat.{u})
    (x : X) (U : Opens X) (hU : x ∈ U) : Type u :=
  ToType (@TopCat.Presheaf.stalk RingCat.{u} _ _ (TopCat.of (U : Type u))
    ((restrictRing X U (toRingSheaf X O)).obj) (⟨x, hU⟩ : (U : Type u)))

/-- The structure of module on the stalk of `F|_U`. -/
noncomputable instance instModuleStalkRestrictMod
    (X : TopCat.{u}) (O : Sheaf (Opens.grothendieckTopology X) CommRingCat.{u})
    (F : SheafOfModules.{u} (toRingSheaf X O))
    (x : X) (U : Opens X) (hU : x ∈ U) :
    Module (restrictStalkRing X O x U hU)
      (ToType (TopCat.Presheaf.stalk (X := TopCat.of (U : Type u))
          ((restrictMod X U (toRingSheaf X O) F).val.presheaf)
          (⟨x, hU⟩ : (U : Type u)))) :=
  PresheafOfModules.instModuleCarrierStalkRingCatCarrierAbPresheafOpensCarrier
    (X := TopCat.of (U : Type u))
    (R := (restrictRing X U (toRingSheaf X O)).obj)
    (restrictMod X U (toRingSheaf X O) F).val
    (⟨x, hU⟩ : (U : Type u))

/-- The structure of module on the stalk of a free module on `U`. -/
noncomputable instance instModuleStalkFree
    (X : TopCat.{u}) (O : Sheaf (Opens.grothendieckTopology X) CommRingCat.{u})
    (x : X) (U : Opens X) (hU : x ∈ U) (ι : Type u) :
    Module (restrictStalkRing X O x U hU)
      (ToType (TopCat.Presheaf.stalk (X := TopCat.of (U : Type u))
          ((SheafOfModules.free.{u} (R := restrictRing X U (toRingSheaf X O)) ι).val.presheaf)
          (⟨x, hU⟩ : (U : Type u)))) :=
  PresheafOfModules.instModuleCarrierStalkRingCatCarrierAbPresheafOpensCarrier
    (X := TopCat.of (U : Type u))
    (R := (restrictRing X U (toRingSheaf X O)).obj)
    (SheafOfModules.free.{u} (R := restrictRing X U (toRingSheaf X O)) ι).val
    (⟨x, hU⟩ : (U : Type u))

/-- The structure of module on the stalk of the structure sheaf of `U`. -/
noncomputable instance instModuleStalkUnit
    (X : TopCat.{u}) (O : Sheaf (Opens.grothendieckTopology X) CommRingCat.{u})
    (x : X) (U : Opens X) (hU : x ∈ U) :
    Module (restrictStalkRing X O x U hU)
      (ToType (TopCat.Presheaf.stalk (X := TopCat.of (U : Type u))
          ((SheafOfModules.unit (restrictRing X U (toRingSheaf X O))).val.presheaf)
          (⟨x, hU⟩ : (U : Type u)))) :=
  PresheafOfModules.instModuleCarrierStalkRingCatCarrierAbPresheafOpensCarrier
    (X := TopCat.of (U : Type u))
    (R := (restrictRing X U (toRingSheaf X O)).obj)
    (SheafOfModules.unit (restrictRing X U (toRingSheaf X O))).val
    (⟨x, hU⟩ : (U : Type u))

/-- The stalk of the restriction of `𝒪` to `U` at `x` is `𝒪_x`. -/
noncomputable def restrictStalkRingEquiv
    (X : TopCat.{u})
    (O : Sheaf (Opens.grothendieckTopology X) CommRingCat.{u})
    (x : X) {U : Opens X} (hU : x ∈ U) :
    restrictStalkRing X O x U hU ≃+* ToType (TopCat.Presheaf.stalk O.obj x) :=
  (PresheafedSpace.restrictStalkIso ⟨X, (toRingSheaf X O).obj⟩ (f := U.inclusion')
    U.isOpenEmbedding' (⟨x, hU⟩ : (U : Type u))).ringCatIsoToRingEquiv.trans
    (preservesColimitIso (forget₂ CommRingCat.{u} RingCat.{u})
      ((OpenNhds.inclusion x).op ⋙ O.obj)).symm.ringCatIsoToRingEquiv

/-- The isomorphism `restrictStalkRingEquiv` on a germ. -/
theorem restrictStalkRingEquiv_germ (X : TopCat.{u})
    (O : Sheaf (Opens.grothendieckTopology X) CommRingCat.{u}) (x : X) {U : Opens X} (hU : x ∈ U)
    (V : Opens (TopCat.of (U : Type u))) (hV : (⟨x, hU⟩ : (U : Type u)) ∈ V)
    (r : (restrictRing X U (toRingSheaf X O)).obj.obj (Opposite.op V)) :
    restrictStalkRingEquiv X O x hU
        (TopCat.Presheaf.germ (X := TopCat.of (U : Type u))
          (restrictRing X U (toRingSheaf X O)).obj V ⟨x, hU⟩ hV r) =
      TopCat.Presheaf.germ O.obj ((inclF X U).obj V) x ⟨⟨x, hU⟩, hV, rfl⟩ r :=
  (congrArg (preservesColimitIso (forget₂ CommRingCat.{u} RingCat.{u})
      ((OpenNhds.inclusion x).op ⋙ O.obj)).inv
    (PresheafedSpace.restrictStalkIso_hom_eq_germ_apply ⟨X, (toRingSheaf X O).obj⟩
      (f := U.inclusion') U.isOpenEmbedding' V (⟨x, hU⟩ : (U : Type u)) hV r)).trans
    (ConcreteCategory.congr_hom (ι_preservesColimitIso_inv (forget₂ CommRingCat.{u} RingCat.{u})
      ((OpenNhds.inclusion x).op ⋙ O.obj)
      (Opposite.op ⟨(inclF X U).obj V, ⟨⟨x, hU⟩, hV, rfl⟩⟩)) r)

/-- The stalk of `F|_U` at `x` is that of `F`. -/
theorem Trivialization.stalk_restrictMod_linearEquiv
    (X : TopCat.{u})
    (O : Sheaf (Opens.grothendieckTopology X) CommRingCat.{u})
    (F : SheafOfModules.{u} (toRingSheaf X O))
    (x : X) {U : Opens X} (hU : x ∈ U) :
    Nonempty
      (@LinearEquiv (restrictStalkRing X O x U hU) (restrictStalkRing X O x U hU) _ _
        (RingHom.id _) (RingHom.id _) _ _
        (ToType (TopCat.Presheaf.stalk (X := TopCat.of (U : Type u))
          ((restrictMod X U (toRingSheaf X O) F).val.presheaf) (⟨x, hU⟩ : (U : Type u))))
        (ToType (TopCat.Presheaf.stalk F.val.presheaf x))
        _ _ _
        (Module.compHom (ToType (TopCat.Presheaf.stalk F.val.presheaf x))
          (restrictStalkRingEquiv X O x hU).toRingHom)) := by
  let e := PresheafedSpace.restrictStalkIso ⟨X, F.val.presheaf⟩ (f := U.inclusion')
    U.isOpenEmbedding' (⟨x, hU⟩ : (U : Type u))
  let : Module (restrictStalkRing X O x U hU) (ToType (TopCat.Presheaf.stalk F.val.presheaf x)) :=
    Module.compHom (ToType (TopCat.Presheaf.stalk F.val.presheaf x))
    (restrictStalkRingEquiv X O x hU).toRingHom
  refine ⟨{ e.addCommGroupIsoToAddEquiv with map_smul' := fun c m ↦ ?_ }⟩
  obtain ⟨V, hV, r, s, rfl, rfl⟩ := AlgebraicGeometry.SheafOfModules.exists_germ_eq_germ_eq
    (X := TopCat.of (U : Type u)) (restrictMod X U (toRingSheaf X O) F).val ⟨x, hU⟩ c m
  have key := PresheafedSpace.restrictStalkIso_hom_eq_germ_apply ⟨X, F.val.presheaf⟩
    (f := U.inclusion') U.isOpenEmbedding' V (⟨x, hU⟩ : (U : Type u)) hV
  refine (congrArg e.hom (PresheafOfModules.germ_ringCat_smul (X := TopCat.of (U : Type u))
    (restrictMod X U (toRingSheaf X O) F).val ⟨x, hU⟩ V hV r s).symm).trans ((key _).trans ?_)
  exact (PresheafOfModules.germ_smul F.val x ((inclF X U).obj V) ⟨⟨x, hU⟩, hV, rfl⟩ r s).trans
    (congrArg₂ (fun (c : ToType (TopCat.Presheaf.stalk O.obj x))
      (m : ToType (TopCat.Presheaf.stalk F.val.presheaf x)) ↦ c • m)
        (restrictStalkRingEquiv_germ X O x hU V hV r).symm (key s).symm)

/-- The comparison of the stalk of `R` as a group and of `R` as a ring, on a germ. -/
private theorem unitStalkIso_inv_germ {X : TopCat.{u}} (R : TopCat.Presheaf RingCat.{u} X) (x : X)
    (U : Opens X) (hx : x ∈ U) (r : R.obj (Opposite.op U)) :
    (preservesColimitIso (forget₂ RingCat.{u} AddCommGrpCat.{u})
        ((OpenNhds.inclusion x).op ⋙ R)).inv
        (TopCat.Presheaf.germ (PresheafOfModules.unit R).presheaf U x hx r) =
      R.germ U x hx r :=
  congrArg (fun f ↦ (ConcreteCategory.hom f) r)
    (ι_preservesColimitIso_inv (forget₂ RingCat.{u} AddCommGrpCat.{u})
      ((OpenNhds.inclusion x).op ⋙ R) (Opposite.op ⟨U, hx⟩))

/-- The stalk of the presheaf of rings `R` as a module is the stalk of `R`. -/
noncomputable def unitStalkLEquiv {X : TopCat.{u}} (R : TopCat.Presheaf RingCat.{u} X) (x : X) :
    (ToType (TopCat.Presheaf.stalk (PresheafOfModules.unit R).presheaf x))
      ≃ₗ[ToType (R.stalk x)]
      (ToType (R.stalk x)) :=
  let e := (preservesColimitIso (forget₂ RingCat.{u} AddCommGrpCat.{u})
    ((OpenNhds.inclusion x).op ⋙ R)).symm.addCommGroupIsoToAddEquiv
  { e with
    map_smul' := fun r m ↦ by
      obtain ⟨U, hU, a, s, rfl, rfl⟩ := AlgebraicGeometry.SheafOfModules.exists_germ_eq_germ_eq
        (PresheafOfModules.unit R) x r m
      refine (congrArg e (PresheafOfModules.germ_ringCat_smul (PresheafOfModules.unit R)
        x U hU a s).symm).trans ((unitStalkIso_inv_germ R x U hU _).trans ?_)
      exact (map_mul (R.germ U x hU).hom a s).trans
        (congrArg (R.germ U x hU a * ·) (unitStalkIso_inv_germ R x U hU s).symm) }

/-- The isomorphism `unitStalkLEquiv` on a germ. -/
theorem unitStalkLEquiv_germ {X : TopCat.{u}}
    (R : X.Presheaf RingCat.{u}) (x : X) (U : Opens X) (hx : x ∈ U) (r : R.obj (.op U)) :
    LocallyFreeRank.unitStalkLEquiv R x
        (TopCat.Presheaf.germ (PresheafOfModules.unit R).presheaf U x hx r) =
      R.germ U x hx r :=
  unitStalkIso_inv_germ R x U hx r

/-- The stalk of the structure sheaf of `U` as a module is the stalk of the sheaf of rings. -/
theorem Trivialization.stalk_unit_linearEquiv
    (X : TopCat.{u})
    (O : Sheaf (Opens.grothendieckTopology X) CommRingCat.{u})
    (x : X) {U : Opens X} (hU : x ∈ U) :
    Nonempty
      ((ToType (TopCat.Presheaf.stalk (X := TopCat.of (U : Type u))
          ((SheafOfModules.unit (restrictRing X U (toRingSheaf X O))).val.presheaf)
          (⟨x, hU⟩ : (U : Type u))))
        ≃ₗ[restrictStalkRing X O x U hU]
        (restrictStalkRing X O x U hU)) := by
  refine ⟨?_⟩
  exact unitStalkLEquiv (X := TopCat.of (U : Type u))
    (R := (restrictRing X U (toRingSheaf X O)).obj) (x := (⟨x, hU⟩ : (U : Type u)))

/-- The stalk of the free module on `ι` is free on `ι`. -/
theorem Trivialization.stalk_free_linearEquiv
    (X : TopCat.{u})
    (O : Sheaf (Opens.grothendieckTopology X) CommRingCat.{u})
    (x : X) {U : Opens X} (hU : x ∈ U)
    (ι : Type u) :
    Nonempty
      ((ToType (TopCat.Presheaf.stalk (X := TopCat.of (U : Type u))
          ((SheafOfModules.free.{u} (R := restrictRing X U (toRingSheaf X O)) ι).val.presheaf)
          (⟨x, hU⟩ : (U : Type u))))
        ≃ₗ[restrictStalkRing X O x U hU]
        (ι →₀ restrictStalkRing X O x U hU)) := by
  classical
  let S := AlgebraicGeometry.SheafOfModules.stalkFunctor (X := TopCat.of (U : Type u))
    (restrictRing X U (toRingSheaf X O)) ⟨x, hU⟩
  have : PreservesColimits S :=
    AlgebraicGeometry.SheafOfModules.stalkFunctor_preservesColimits _ _
  obtain ⟨eUnit⟩ := Trivialization.stalk_unit_linearEquiv X O x hU
  exact ⟨((PreservesCoproduct.iso S (fun _ : ι ↦ SheafOfModules.unit _)).trans
    (ModuleCat.coprodIsoDirectSum _)).toLinearEquiv.trans
      ((DirectSum.congrLinearEquiv (fun _ : ι ↦ eUnit)).trans
        (finsuppLEquivDirectSum _ _ ι).symm)⟩

/-- If `F` has a trivialization with index set `I` at `x`, then `F_x` is free on `I`. -/
theorem Trivialization.stalk_linearEquiv_finsupp
    (X : TopCat.{u})
    (O : Sheaf (Opens.grothendieckTopology X) CommRingCat.{u})
    (F : SheafOfModules.{u} (toRingSheaf X O))
    (x : X) {U : Opens X} (hU : x ∈ U)
    (t : Trivialization X (toRingSheaf X O) F U) :
    Nonempty (ToType (TopCat.Presheaf.stalk F.val.presheaf x)
      ≃ₗ[ToType (TopCat.Presheaf.stalk O.obj x)]
      (t.ι →₀ ToType (TopCat.Presheaf.stalk O.obj x))) := by
  classical
  let e := restrictStalkRingEquiv X O x hU
  obtain ⟨ea⟩ := Trivialization.stalk_restrictMod_linearEquiv X O F x hU
  obtain ⟨eb⟩ := Trivialization.stalk_free_linearEquiv X O x hU t.ι
  let mid := stalkLEquivOfIso (X := TopCat.of (U : Type u))
    (R := (restrictRing X U (toRingSheaf X O)).obj)
    ((SheafOfModules.forget (restrictRing X U (toRingSheaf X O))).mapIso t.iso)
    (⟨x, hU⟩ : (U : Type u))
  let g := ea.symm.trans (mid.trans eb)
  let := Module.compHom (ToType (TopCat.Presheaf.stalk F.val.presheaf x)) e.toRingHom
  refine ⟨{ g.toAddEquiv.trans (Finsupp.mapRange.addEquiv e.toAddEquiv) with
    map_smul' := fun c m ↦ ?_ }⟩
  obtain ⟨c, rfl⟩ := e.surjective c
  refine (congrArg (Finsupp.mapRange.addEquiv e.toAddEquiv) (g.map_smul c m)).trans ?_
  ext i
  exact map_mul e c (g m i)

/-- Two trivializations at a point where the stalk of `𝒪` is not zero have the same rank. -/
theorem Trivialization.rank_eq_of_mem
    (X : TopCat.{u})
    (O : Sheaf (Opens.grothendieckTopology X) CommRingCat.{u})
    (hO : StalksNontrivial X O)
    (F : SheafOfModules.{u} (toRingSheaf X O))
    (x : X) {U V : Opens X} (hU : x ∈ U) (hV : x ∈ V)
    (t : Trivialization X (toRingSheaf X O) F U)
    (s : Trivialization X (toRingSheaf X O) F V) :
    t.rank = s.rank := by
  classical
  obtain ⟨et⟩ := Trivialization.stalk_linearEquiv_finsupp X O F x hU t
  obtain ⟨es⟩ := Trivialization.stalk_linearEquiv_finsupp X O F x hV s
  have : Nontrivial (ToType (TopCat.Presheaf.stalk O.obj x)) := hO x
  have : StrongRankCondition (ToType (TopCat.Presheaf.stalk O.obj x)) :=
    commRing_strongRankCondition _
  have hrank : Module.rank (ToType (TopCat.Presheaf.stalk O.obj x))
      (s.ι →₀ ToType (TopCat.Presheaf.stalk O.obj x))
      = Module.rank (ToType (TopCat.Presheaf.stalk O.obj x))
        (t.ι →₀ ToType (TopCat.Presheaf.stalk O.obj x)) :=
    (es.symm.trans et).rank_eq
  rw [rank_finsupp_self, rank_finsupp_self] at hrank
  simp only [Cardinal.lift_id] at hrank
  change Cardinal.mk t.ι = Cardinal.mk s.ι
  exact hrank.symm

/-- Let the stalks of `𝒪` be nonzero and `F` locally free.  Then there is a locally constant
function with value the rank of every trivialization at its points. -/
@[stacks 01C9,
  ega "0 5.4.1" "n(x) locally constant",
  sga "6 I 6.0" "existence of rg_U(L)",
  sga "5 VII 3.2" "more general"]
theorem exists_locallyConstant_rank
    (X : TopCat.{u})
    (O : Sheaf (Opens.grothendieckTopology X) CommRingCat.{u})
    (hO : StalksNontrivial X O)
    (F : SheafOfModules.{u} (toRingSheaf X O))
    (hF : IsLocallyFree X (toRingSheaf X O) F) :
    ∃ rankF : X → Cardinal.{u},
      IsLocallyConstant rankF ∧
      ∀ (x : X) (U : Opens X), x ∈ U →
        ∀ t : Trivialization X (toRingSheaf X O) F U, t.rank = rankF x := by
  classical
  set Ux : X → Opens X := fun x ↦ (hF x).choose with hUx
  have hxUx : ∀ x, x ∈ Ux x := fun x ↦ (hF x).choose_spec.1
  have hne : ∀ x, Nonempty (Trivialization X (toRingSheaf X O) F (Ux x)) :=
    fun x ↦ (hF x).choose_spec.2
  set tx : ∀ x, Trivialization X (toRingSheaf X O) F (Ux x) := fun x ↦ (hne x).some with htx
  refine ⟨fun x ↦ (tx x).rank, ?_, ?_⟩
  · -- LOCAL CONSTANCY.  We show `rankF` is constant on each chosen neighbourhood `Ux x`.
    rw [IsLocallyConstant.iff_exists_open]
    intro x
    refine ⟨(Ux x : Set X), (Ux x).isOpen, hxUx x, ?_⟩
    intro y hy
    exact Trivialization.rank_eq_of_mem X O hO F y (hxUx y) hy (tx y) (tx x)
  · -- MATCHING PROPERTY / WELL-DEFINEDNESS.  For any `x`, open `U ∋ x` and trivialisation
    intro x U hxU t
    exact Trivialization.rank_eq_of_mem X O hO F x hxU (hxUx x) t (tx x)

end LocallyFreeRank

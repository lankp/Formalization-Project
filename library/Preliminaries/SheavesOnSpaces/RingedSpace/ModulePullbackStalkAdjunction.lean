/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/RingedSpace/ModulePullbackStalkAdjunction.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
names of modules; the proofs.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Stalk
public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import Preliminaries.SheavesOnSpaces.Functors.Module.RingedSpace
import Preliminaries.SheavesOnSpaces.RingedSpace.StalkModulePullback

/-!
# The stalks of the pullback of a sheaf of modules, on germs

Let `f : X ⟶ Y` be a morphism of ringed spaces, `x` a point of `X` and `G` a sheaf of
`𝒪_Y`-modules.

## Main results

* `RingedSpaceModuleAdjunction.exists_modulePullbackStalkLinearEquiv`: there is an isomorphism
  `(f^* G)_x ≅ 𝒪_{X,x} ⊗ G_{f(x)}` that sends the germ of the pullback of a section `s` to
  `1 ⊗ s_{f(x)}`.

## References

* [Stacks Project, Tag 0098](https://stacks.math.columbia.edu/tag/0098)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory DCAG.RingedSpace Opposite SemilinearStalk TopologicalSpace
open scoped TensorProduct

universe u

namespace RingedSpaceModuleAdjunction

/-- The stalk of the structure sheaf, taken as a sheaf of rings. It is an `abbrev` so that the
instances on stalks apply. -/
private noncomputable abbrev ringStalk (X : RingedSpace.{u, u}) (x : X) : RingCat.{u} :=
  TopCat.Presheaf.stalk (C := RingCat.{u}) (X := X.carrier) (structureSheafRing X).obj x

variable {X Y : RingedSpace.{u, u}} (f : X ⟶ Y)

/-- Isomorphisms `σ : R ≅ R'` and `ρ : S ≅ S'` that are compatible with `R ⟶ S` and `R' ⟶ S'`, and
with the actions of `R` and `R'` on `M`, give `S ⊗[R] M ≅ S' ⊗[R'] M`. -/
private theorem exists_tensorProduct_addEquiv {R R' S S' M : Type*} [CommRing R] [CommRing R']
    [CommRing S] [CommRing S'] [Algebra R S] [Algebra R' S'] [AddCommGroup M] [Module R M]
    [Module R' M] (σ : R ≃+* R') (ρ : S ≃+* S')
    (hρ : ∀ r, ρ (algebraMap R S r) = algebraMap R' S' (σ r)) (hσ : ∀ r (m : M), r • m = σ r • m) :
    ∃ t : S ⊗[R] M ≃+ S' ⊗[R'] M,
      (∀ c z, t (c • z) = ρ c • t z) ∧ ∀ c m, t (c ⊗ₜ m) = ρ c ⊗ₜ m := by
  let σ' : R →+* R' := σ
  let : RingHomInvPair σ' (σ.symm : R' →+* R) := .of_ringEquiv σ
  let : RingHomInvPair (σ.symm : R' →+* R) σ' := .of_ringEquiv_symm σ
  let a : S ≃ₛₗ[σ'] S' :=
    { ρ.toAddEquiv with
      map_smul' r c := by
        change ρ (r • c) = σ r • ρ c
        rw [Algebra.smul_def, map_mul, hρ, Algebra.smul_def] }
  let b : M ≃ₛₗ[σ'] M := { AddEquiv.refl M with map_smul' := hσ }
  refine ⟨(TensorProduct.congr a b).toAddEquiv, fun c z ↦ ?_, fun _ _ ↦ rfl⟩
  induction z using TensorProduct.inductionOn with
  | tmul d m => exact congrArg (· ⊗ₜ m) (map_mul ρ c d)
  | add z w hz hw => rw [smul_add, map_add, hz, hw, map_add, smul_add]

/-- The two stalks of the structure sheaves, as sheaves of rings and of commutative rings, are
compatible with the maps `𝒪_{Y,f(x)} ⟶ 𝒪_{X,x}`. -/
private theorem commStalkRingEquiv_stalkRingMap (x : X)
    (r : ringStalk Y (f.hom.base x)) :
    commStalkRingEquiv X.presheaf x ((stalkRingMap f x).hom r) =
      (f.hom.stalkMap x).hom (commStalkRingEquiv Y.presheaf (f.hom.base x) r) := by
  obtain ⟨V, hV, a, rfl⟩ := TopCat.Presheaf.exists_germ_eq (structureSheafRing Y).obj r
  exact ((congrArg (commStalkRingEquiv X.presheaf x) (stalkRingMap_germ f x V hV a)).trans
    (commStalkRingEquiv_germ X.presheaf x _ hV _)).trans
    ((PresheafedSpace.stalkMap_germ_apply f.hom V x hV a).symm.trans
      (congrArg (f.hom.stalkMap x).hom
        (commStalkRingEquiv_germ Y.presheaf (f.hom.base x) V hV a)).symm)

/-- The isomorphism `(f^* G)_x ≅ 𝒪_{X,x} ⊗ G_{f(x)}` sends the germ of the pullback of `s` to
`1 ⊗ s_{f(x)}`. -/
private theorem stalkModulePullbackIso_hom_germ (G : SheafOfModules.{u} (structureSheafRing Y))
    (x : X) (V : Opens Y.carrier) (hx : f.hom.base x ∈ V) (s : G.val.obj (op V)) :
    letI := structureStalkCommRing Y (f.hom.base x)
    letI := structureStalkCommRing X x
    letI := (stalkRingMap f x).hom.toAlgebra
    (stalkModulePullbackIso f x G).hom.hom
        (TopCat.Presheaf.germ ((modulePullback f).obj G).val.presheaf ((opensMap f).obj V) x hx
          (((modulePullbackPushforwardAdjunction f).unit.app G).val.app (op V) s)) =
      (1 : ringStalk X x) ⊗ₜ[ringStalk Y (f.hom.base x)]
        TopCat.Presheaf.germ G.val.presheaf V (f.hom.base x) hx s := by
  have h := unit_conjugateEquiv_symm (stalkBaseChangeAdjunction f x) (stalkPullbackAdjunction f x)
    (pushforwardSkyscraperIso f x).inv G
  exact (congrArg (fun φ ↦ φ.val.app (op V) s ⟨hx⟩) h).symm

/-- For a morphism `f : X ⟶ Y` of ringed spaces and a sheaf of `𝒪_Y`-modules `G`, there is an
isomorphism `(f^* G)_x ≅ 𝒪_{X,x} ⊗ G_{f(x)}` of `𝒪_{X,x}`-modules that sends the germ of the
pullback of a section `s` to `1 ⊗ s_{f(x)}`
([Stacks Project, Tag 0098](https://stacks.math.columbia.edu/tag/0098)). -/
@[stacks 0098]
theorem exists_modulePullbackStalkLinearEquiv (G : SheafOfModules.{u} (structureSheafRing Y))
    (x : X) :
    let G' : PresheafOfModules (Y.presheaf ⋙ forget₂ CommRingCat RingCat) := G.val
    let P' : PresheafOfModules (X.presheaf ⋙ forget₂ CommRingCat RingCat) :=
      ((modulePullback f).obj G).val
    letI : Algebra (Y.presheaf.stalk (f.hom.base x)) (X.presheaf.stalk x) :=
      (f.hom.stalkMap x).hom.toAlgebra
    ∃ e : ↑(TopCat.Presheaf.stalk P'.presheaf x) ≃ₗ[X.presheaf.stalk x]
        TensorProduct (Y.presheaf.stalk (f.hom.base x)) (X.presheaf.stalk x)
          ↑(TopCat.Presheaf.stalk G'.presheaf (f.hom.base x)),
      ∀ (V : Opens Y.carrier) (hx : f.hom.base x ∈ V) (s : G.val.obj (op V)),
        e (TopCat.Presheaf.germ P'.presheaf ((opensMap f).obj V) x hx
            (((modulePullbackPushforwardAdjunction f).unit.app G).val.app (op V) s)) =
          (1 : X.presheaf.stalk x) ⊗ₜ[Y.presheaf.stalk (f.hom.base x)]
            TopCat.Presheaf.germ G'.presheaf V (f.hom.base x) hx s := by
  intro G' P'
  let := structureStalkCommRing Y (f.hom.base x)
  let := structureStalkCommRing X x
  let := (stalkRingMap f x).hom.toAlgebra
  let : Algebra (Y.presheaf.stalk (f.hom.base x)) (X.presheaf.stalk x) :=
    (f.hom.stalkMap x).hom.toAlgebra
  let ρ : ringStalk X x ≃+* X.presheaf.stalk x := commStalkRingEquiv X.presheaf x
  let σ : ringStalk Y (f.hom.base x) ≃+* Y.presheaf.stalk (f.hom.base x) :=
    commStalkRingEquiv Y.presheaf (f.hom.base x)
  obtain ⟨t, ht, ht'⟩ := exists_tensorProduct_addEquiv σ ρ (commStalkRingEquiv_stalkRingMap f x)
    fun r m ↦ (comm_smul_eq Y.presheaf (f.hom.base x) G' r m).symm
  let e₀ := (stalkModulePullbackIso f x G).toLinearEquiv
  refine ⟨{ e₀.toAddEquiv.trans t with map_smul' c m := ?_ }, fun V hx s ↦ ?_⟩
  · obtain ⟨c, rfl⟩ := ρ.surjective c
    exact (congrArg (fun m ↦ t (e₀ m)) (comm_smul_eq X.presheaf x P' c m)).trans
      ((congrArg t (map_smul e₀ c m)).trans (ht c (e₀ m)))
  · exact (congrArg t (stalkModulePullbackIso_hom_germ f G x V hx s)).trans
      ((ht' _ _).trans (congrArg (· ⊗ₜ _) (map_one ρ)))

end RingedSpaceModuleAdjunction

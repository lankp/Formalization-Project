/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/ExteriorPowerProdSheaf.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.ExteriorPowerProdStalk
public import Preliminaries.ModulesOnSites.Sheaf.HomogeneousProdLeft
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.ExteriorAlgebraPullbackIso
public import SchemeTheory.MorphismsOfSchemes.Differentials.Functoriality
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.ExteriorPowerFunctorial
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorBifunctorStalk
public import Preliminaries.Tags.StacksAttribute
public import Preliminaries.ModulesOnSites.Sheaf.StalkwiseExactness

/-!
# Exterior powers and stalks
-/

@[expose] public section

open CategoryTheory CategoryTheory.Sheaf CategoryTheory.Limits TopologicalSpace Opposite
open scoped DirectSum TensorProduct

universe v u w a

namespace SheafOfModules.GradedAlgebra

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  {Osharp : Sheaf J CommRingCat.{w}} {A B : GradedAlgebra.{w, w} (toRingCat J Osharp)}
  {M N : SheafOfModules.{w} (toRingCat J Osharp)}

/-- Let the homomorphism `g : A ⟶ B` of sheaves of graded algebras extend `f : M ⟶ N` in degree one.
Then it takes the product of sections `s₀, …, s_{p-1}` of `M` to that of `f(s₀), …, f(s_{p-1})`. -/
theorem UnitalHom.app_homogeneousProd_comp {ii : M ⟶ A.piece 1} {kk : N ⟶ B.piece 1}
    (g : UnitalHom A B) (f : M ⟶ N) (hg : ii ≫ g.app 1 = f ≫ kk) (V : Cᵒᵖ) (p : ℕ)
    (s : Fin p → M.val.obj V) :
    (g.app (p : ℤ)).val.app V (A.toPresheafGradedAlgebra.homogeneousProd V p
        fun i ↦ ii.val.app V (s i)) =
      B.toPresheafGradedAlgebra.homogeneousProd V p
        fun i ↦ kk.val.app V (f.val.app V (s i)) := by
  refine (g.app_homogeneousProd V p _).trans ?_
  refine congrArg (B.toPresheafGradedAlgebra.homogeneousProd V p) (funext fun i ↦ ?_)
  exact congrArg (fun h : M ⟶ B.piece 1 ↦ h.val.app V (s i)) hg

end SheafOfModules.GradedAlgebra

namespace DCAG

section Generic

variable {R : Type*} [CommRing R]

/-- The isomorphism of exterior powers of a linear equivalence `e` takes `w₁ ∧ … ∧ wₙ` to
`e(w₁) ∧ … ∧ e(wₙ)`. -/
theorem exteriorPowerCongr_ιMulti {M N : Type*} [AddCommGroup M]
    [Module R M] [AddCommGroup N] [Module R N] (n : ℕ) (e : M ≃ₗ[R] N) (w : Fin n → M) :
    exteriorPowerCongr n e (exteriorPower.ιMulti R n w) =
      exteriorPower.ιMulti R n fun i ↦ e (w i) := by
  refine Subtype.ext ?_
  rw [exteriorPowerCongr_coe, exteriorPower.ιMulti_apply_coe, exteriorPower.ιMulti_apply_coe,
    ExteriorAlgebra.map_apply_ιMulti]
  rfl

/-- **Two linear maps out of a tensor product agree as soon as they agree on the pure tensors of
pairs drawn from spanning sets of the two factors.** -/
theorem TensorProduct.linearMap_ext_of_span₂ {R : Type*} [CommRing R] {M N P : Type*}
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [AddCommGroup P] [Module R P]
    {SM : Set M} {SN : Set N} (hM : Submodule.span R SM = ⊤) (hN : Submodule.span R SN = ⊤)
    (f g : TensorProduct R M N →ₗ[R] P)
    (h : ∀ m ∈ SM, ∀ n ∈ SN, f (m ⊗ₜ[R] n) = g (m ⊗ₜ[R] n)) :
    f = g := by
  have step : ∀ n ∈ SN, ∀ m : M, f (m ⊗ₜ[R] n) = g (m ⊗ₜ[R] n) := by
    intro n hn
    have := LinearMap.ext_on (R := R) (s := SM) hM
      (f := f.comp ((_root_.TensorProduct.mk R M N).flip n))
      (g := g.comp ((_root_.TensorProduct.mk R M N).flip n))
      (fun m hm => h m hm n hn)
    exact fun m => LinearMap.congr_fun this m
  refine _root_.TensorProduct.ext' fun m n => ?_
  have := LinearMap.ext_on (R := R) (s := SN) hN
    (f := f.comp (_root_.TensorProduct.mk R M N m))
    (g := g.comp (_root_.TensorProduct.mk R M N m))
    (fun n hn => step n hn m)
  exact LinearMap.congr_fun this n

end Generic

end DCAG

namespace SheafOfModules

section Germs

variable {X : TopCat.{u}} {Osharp : Sheaf (Opens.grothendieckTopology ↥X) CommRingCat.{u}}
  {F : SheafOfModules.{u} (toRingCat (Opens.grothendieckTopology ↥X) Osharp)}
  (AF : TensorExteriorSymmetricAlgebras (Opens.grothendieckTopology ↥X) F)

/-- The two homomorphisms on stalks of a morphism of sheaves of modules agree. -/
theorem stalkMap_hom_eq_stalkMapL (x : ↥X)
    {M N : SheafOfModules.{u} (toRingCat (Opens.grothendieckTopology ↥X) Osharp)} (f : M ⟶ N)
    (m : ↑(TopCat.Presheaf.stalk M.val.presheaf x)) :
    (AlgebraicGeometry.SheafOfModules.stalkMap
        (toRingCat (Opens.grothendieckTopology ↥X) Osharp) x f).hom m =
      PresheafOfModules.stalkMapL x f.val m := by
  obtain ⟨U, hU, s, rfl⟩ := TopCat.Presheaf.exists_germ_eq M.val.presheaf m
  exact (AlgebraicGeometry.SheafOfModules.stalkMap_germ _ x f U hU s).trans
    (PresheafOfModules.stalkMapL_germ x f.val U hU s).symm

/-- The germs at `x` of the wedges `s₀ ∧ ⋯ ∧ s_{p-1}` of local sections of `F`, as a subset of
the stalk of `⋀ᵖ F`; each wedge is written with the data of the exterior algebra alone, as the
ordered product of the images of the `sᵢ` under its degree-one generator. -/
def germWedgeSet (p : ℕ) (x : ↥X) :
    Set ↑(TopCat.Presheaf.stalk (AF.exteriorPower p).val.presheaf x) :=
  {z | ∃ (U : Opens ↥X) (hx : x ∈ U) (s : Fin p → F.val.obj (op U)),
    z = TopCat.Presheaf.germ (AF.exteriorPower p).val.presheaf U x hx
      (AF.exterior.toPresheafGradedAlgebra.homogeneousProd (op U) p
        fun i => AF.exteriorGenerator.val.app (op U) (s i))}

/-- Every wedge of germs is the germ of a wedge of local sections: a finite family of germs is a
family of germs of sections over one common neighbourhood, and the comparison of Tag 01CH in
degree `p` carries the germ of the wedge of those sections to the wedge of the germs. -/
theorem symm_ιMulti_mem_germWedgeSet (p : ℕ) (x : ↥X)
    (v : Fin p → ↑(TopCat.Presheaf.stalk F.val.presheaf x)) :
    (AF.exteriorPowerStalkEquiv p x).symm
        (exteriorPower.ιMulti ↑(TopCat.Presheaf.stalk Osharp.obj x) p v) ∈
      germWedgeSet AF p x := by
  choose U hU s hs using fun i : Fin p => TopCat.Presheaf.exists_germ_eq F.val.presheaf (v i)
  have hW : x ∈ (⨅ i, U i : Opens ↥X) := by
    have h : x ∈ (↑(⨅ i, U i) : Set ↥X) := by
      rw [Opens.coe_iInf]
      exact Set.mem_iInter.2 hU
    exact h
  refine ⟨(⨅ i, U i : Opens ↥X), hW, fun i => F.val.map (homOfLE (iInf_le U i)).op (s i), ?_⟩
  refine (LinearEquiv.symm_apply_eq (AF.exteriorPowerStalkEquiv p x)).2 ?_
  refine Eq.trans ?_ (exteriorPowerStalkEquiv_germ_homogeneousProd
    AF.exterior AF.exteriorGenerator AF.exterior_isExteriorAlgebra p x
    (⨅ i, U i : Opens ↥X) hW (fun i => F.val.map (homOfLE (iInf_le U i)).op (s i))).symm
  exact congrArg (exteriorPower.ιMulti ↑(TopCat.Presheaf.stalk Osharp.obj x) p)
    (funext fun i => ((TopCat.Presheaf.germ_res_apply F.val.presheaf
      (homOfLE (iInf_le U i)) x hW (s i)).trans (hs i)).symm)

/-- **Germs of wedges of local sections span the stalk of an exterior power.** The stalk of
`⋀ᵖ F` at `x` is `⋀ᵖ (F_x)` (Tag 01CH in degree `p`), in which the wedges of germs span, and
every wedge of germs is a germ of a wedge of local sections
(`SheafOfModules.symm_ιMulti_mem_germWedgeSet`). -/
theorem span_germWedgeSet_eq_top (p : ℕ) (x : ↥X) :
    Submodule.span ↑(TopCat.Presheaf.stalk Osharp.obj x) (germWedgeSet AF p x) = ⊤ := by
  refine eq_top_iff.2 fun z _ => ?_
  have hspan : ∀ y ∈ Submodule.span ↑(TopCat.Presheaf.stalk Osharp.obj x)
        (Set.range (exteriorPower.ιMulti ↑(TopCat.Presheaf.stalk Osharp.obj x) p
          (M := ↑(TopCat.Presheaf.stalk F.val.presheaf x)))),
      (AF.exteriorPowerStalkEquiv p x).symm y ∈
        Submodule.span ↑(TopCat.Presheaf.stalk Osharp.obj x) (germWedgeSet AF p x) := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem w hw =>
        obtain ⟨v, rfl⟩ := hw
        exact Submodule.subset_span (symm_ιMulti_mem_germWedgeSet AF p x v)
    | zero => rw [LinearEquiv.map_zero]; exact Submodule.zero_mem _
    | add a b _ _ ha hb => rw [LinearEquiv.map_add]; exact Submodule.add_mem _ ha hb
    | smul r a _ ha => rw [LinearEquiv.map_smul]; exact Submodule.smul_mem _ r ha
  have hz := hspan (AF.exteriorPowerStalkEquiv p x z)
    (by rw [exteriorPower.ιMulti_span]; exact Submodule.mem_top)
  rwa [LinearEquiv.symm_apply_apply] at hz

/-- Tag 01CH in degree `p`, for a package of the three algebras: the germ of the wedge
`s₀ ∧ ⋯ ∧ s_{p-1}` of local sections goes to the wedge of the germs. -/
theorem exteriorPowerStalkEquiv_germ_wedge (p : ℕ) (x : ↥X) (U : Opens ↥X) (hx : x ∈ U)
    (s : Fin p → F.val.obj (op U)) :
    AF.exteriorPowerStalkEquiv p x
        (TopCat.Presheaf.germ (AF.exteriorPower p).val.presheaf U x hx
          (AF.exterior.toPresheafGradedAlgebra.homogeneousProd (op U) p
            fun i => AF.exteriorGenerator.val.app (op U) (s i))) =
      exteriorPower.ιMulti ↑(TopCat.Presheaf.stalk Osharp.obj x) p
        fun i => TopCat.Presheaf.germ F.val.presheaf U x hx (s i) :=
  exteriorPowerStalkEquiv_germ_homogeneousProd AF.exterior AF.exteriorGenerator
    AF.exterior_isExteriorAlgebra p x U hx s

/-- The inverse form of `SheafOfModules.exteriorPowerStalkEquiv_germ_wedge`: a wedge of germs of
local sections is the germ of the wedge of those sections. -/
theorem exteriorPowerStalkEquiv_symm_ιMulti_germ (p : ℕ) (x : ↥X) (U : Opens ↥X) (hx : x ∈ U)
    (s : Fin p → F.val.obj (op U)) :
    (AF.exteriorPowerStalkEquiv p x).symm
        (exteriorPower.ιMulti ↑(TopCat.Presheaf.stalk Osharp.obj x) p
          fun i => TopCat.Presheaf.germ F.val.presheaf U x hx (s i)) =
      TopCat.Presheaf.germ (AF.exteriorPower p).val.presheaf U x hx
        (AF.exterior.toPresheafGradedAlgebra.homogeneousProd (op U) p
          fun i => AF.exteriorGenerator.val.app (op U) (s i)) :=
  (LinearEquiv.symm_apply_eq _).2 (exteriorPowerStalkEquiv_germ_wedge AF p x U hx s).symm

/-- A wedge of local sections may be shrunk to a smaller neighbourhood of the point without
changing its germ: restricting the sections and wedging again gives the same germ. -/
theorem germ_homogeneousProd_res (p : ℕ) (x : ↥X) {U V : Opens ↥X} (hUV : V ≤ U)
    (hxU : x ∈ U) (hxV : x ∈ V) (s : Fin p → F.val.obj (op U)) :
    TopCat.Presheaf.germ (AF.exteriorPower p).val.presheaf U x hxU
        (AF.exterior.toPresheafGradedAlgebra.homogeneousProd (op U) p
          fun i => AF.exteriorGenerator.val.app (op U) (s i)) =
      TopCat.Presheaf.germ (AF.exteriorPower p).val.presheaf V x hxV
        (AF.exterior.toPresheafGradedAlgebra.homogeneousProd (op V) p
          fun i => AF.exteriorGenerator.val.app (op V) (F.val.map (homOfLE hUV).op (s i))) := by
  refine Eq.trans (TopCat.Presheaf.germ_res_apply (AF.exteriorPower p).val.presheaf
    (homOfLE hUV) x hxV (AF.exterior.toPresheafGradedAlgebra.homogeneousProd (op U) p
      fun i => AF.exteriorGenerator.val.app (op U) (s i))).symm ?_
  refine congrArg (TopCat.Presheaf.germ (AF.exteriorPower p).val.presheaf V x hxV) ?_
  refine Eq.trans (AF.exterior.toPresheafGradedAlgebra.homogeneousProd_naturality
    (homOfLE hUV).op p (fun i => AF.exteriorGenerator.val.app (op U) (s i))) ?_
  exact congrArg (AF.exterior.toPresheafGradedAlgebra.homogeneousProd (op V) p)
    (funext fun i => (PresheafOfModules.naturality_apply AF.exteriorGenerator.val
      (homOfLE hUV).op (s i)).symm)

end Germs

end SheafOfModules

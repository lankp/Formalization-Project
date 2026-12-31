/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ChartTransNonNested/RelativeProj.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.ConstructionsOfSchemes.ProjTwistCocycle.Pointwise

/-!
# Glueing the twisting sheaves on a relative `Proj`

Let `A` be a quasi-coherent graded algebra over a scheme `S`. For affine opens `W ⊆ U` of `S`, the
twisting sheaves `𝒪(n)` on `Proj A(U)` and `Proj A(W)` are isomorphic over `W` [Stacks, Tag 01NO].
These isomorphisms satisfy the cocycle condition. So they extend to all pairs of affine opens, and
the twisting sheaves glue to a module on the relative `Proj` [Stacks, Tag 01NR].

## Main definitions

* `meetLoc`: for an affine open `m ⊆ W ⊓ U`, the isomorphism over `m` between the twists on `Proj
  A(U)` and `Proj A(W)` through the twist on `Proj A(m)`.
* `cmpGen`: for affine opens `W` and `U` of the base such that the inverse image of `W` is contained
  in that of `U`, the isomorphism over `W` between the direct images of the `n`-th twists on `Proj
  A(U)` and `Proj A(W)`.
* `modelData`: the glueing data of the `n`-th twists on the `Proj A(U)`, for `U` affine.
* `gluedTwist`: the module on the relative `Proj` obtained by glueing the `n`-th twists.
* `chartIso`: the restriction of the glued twist to `Proj A(U)` is the `n`-th twist.

## Main results

* `meetLoc_agreeOn_of_le`: for affine opens `k ⊆ m ⊆ W ⊓ U`, the isomorphisms `meetLoc` for `m` and
  `k` are equal over `k`.
* `meetLoc_agreeOn`: for affine opens `m, m' ⊆ W ⊓ U`, the isomorphisms `meetLoc` are equal over
  every open which lies over both.
* `cmpGen_comp`: the isomorphisms `cmpGen` satisfy the cocycle condition for three affine opens with
  nested inverse images.
* `le_iSup_preimage_affine_le`: the inverse image of an open `T` of the base is covered by the
  inverse images of the affine opens contained in `T`.
* `le_iSup_preimage_inf`: an open which lies over `P` and `Q` is covered by the inverse images of
  the affine opens contained in `P ⊓ Q`.
* `le_iSup_preimage_inf₃`: an open which lies over `P`, `Q` and `R` is covered by the inverse images
  of the affine opens contained in `P ⊓ Q ⊓ R`.

## References

* [Stacks Project, Tag 01NO](https://stacks.math.columbia.edu/tag/01NO)
* [Stacks Project, Tag 01NR](https://stacks.math.columbia.edu/tag/01NR)
* [Stacks Project, Tag 00AN](https://stacks.math.columbia.edu/tag/00AN)
-/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace Opposite AlgebraicGeometry
open AlgebraicGeometry.ProjectiveSpectrum.Proj
open DCAG.AlgebraicGeometry.ChartTransNonNested
open DCAG.AlgebraicGeometry.RelativeProjBridge
open DCAG.AlgebraicGeometry.RelativeProj

namespace DCAG.AlgebraicGeometry.ChartTransRelativeProj

attribute [local implicit_reducible] TopCat.Sheaf sheafCompose AlgebraicGeometry.Proj
attribute [local instance_reducible] ProjectiveSpectrum.top

universe u

variable {S : Scheme.{u}} (A : SheafGradedAlgebra S)

/-! ### Affine opens with nested inverse images -/

/-- The direct image of a twist on the relative `Proj` is a sheaf. -/
theorem isSheaf_pushChart (W : S.Opens) (hW : IsAffineOpen W) (n : ℤ) :
    CategoryTheory.Presheaf.IsSheaf (Opens.grothendieckTopology (relativeProj A).scheme)
      (pushforwardVal ((relativeProj A).chart W hW)
        (twistingSheaf (A.grading W) n)).presheaf :=
  ((Scheme.Modules.pushforward ((relativeProj A).chart W hW)).obj
    (twistingSheaf (A.grading W) n)).isSheaf

/-- The inverse image of an open `T` of the base is covered by the inverse images of the affine
opens contained in `T`. -/
theorem le_iSup_preimage_affine_le (T : S.Opens) :
    (relativeProj A).toBase ⁻¹ᵁ T
      ≤ ⨆ m : {m : S.affineOpens // (m.1 : S.Opens) ≤ T},
          (relativeProj A).toBase ⁻¹ᵁ (m.1.1 : S.Opens) := by
  intro x hx
  obtain ⟨m, hmmem, hxm, hmT⟩ :=
    Opens.isBasis_iff_nbhd.mp S.isBasis_affineOpens
      (show (relativeProj A).toBase x ∈ T from hx)
  exact Opens.mem_iSup.mpr ⟨⟨⟨m, hmmem⟩, fun _ hy ↦ hmT hy⟩, hxm⟩

/-- An open which lies over `P` and `Q` is covered by the inverse images of the affine opens
contained in `P ⊓ Q`. -/
theorem le_iSup_preimage_inf (P Q : S.Opens) (V : (relativeProj A).scheme.Opens)
    (hP : V ≤ (relativeProj A).toBase ⁻¹ᵁ P) (hQ : V ≤ (relativeProj A).toBase ⁻¹ᵁ Q) :
    V ≤ ⨆ r : {r : S.affineOpens // (r.1 : S.Opens) ≤ P ⊓ Q},
        (relativeProj A).toBase ⁻¹ᵁ (r.1.1 : S.Opens) := by
  refine le_trans (fun x hx ↦ ?_) (le_iSup_preimage_affine_le A (P ⊓ Q))
  exact ⟨hP hx, hQ hx⟩

section Glue

variable (W U : S.Opens) (hW : IsAffineOpen W) (hU : IsAffineOpen U) (n : ℤ)

/-- The affine opens of the base contained in `W ⊓ U`. -/
abbrev meetIndex : Type u := {m : S.affineOpens // (m.1 : S.Opens) ≤ W ⊓ U}

/-- For an affine open `m ⊆ W ⊓ U`, the isomorphism over `m` between the twists on `Proj A(U)` and
`Proj A(W)` through the twist on `Proj A(m)`. -/
def meetLoc (m : meetIndex W U) :
    TopCat.Sheaf.LocalModuleEquiv
      (pushforwardVal ((relativeProj A).chart U hU) (twistingSheaf (A.grading U) n))
      (pushforwardVal ((relativeProj A).chart W hW) (twistingSheaf (A.grading W) n))
      ((relativeProj A).toBase ⁻¹ᵁ (m.1.1 : S.Opens)) :=
  modelPair (cmpNested A (m.1.1 : S.Opens) U (m.2.trans inf_le_right) m.1.2 hU n)
    (cmpNested A (m.1.1 : S.Opens) W (m.2.trans inf_le_left) m.1.2 hW n)

/-- An open which lies over `P`, `Q` and `R` is covered by the inverse images of the affine opens
contained in `P ⊓ Q ⊓ R`. -/
theorem le_iSup_preimage_inf₃ (P Q R : S.Opens) (V : (relativeProj A).scheme.Opens)
    (hP : V ≤ (relativeProj A).toBase ⁻¹ᵁ P) (hQ : V ≤ (relativeProj A).toBase ⁻¹ᵁ Q)
    (hR : V ≤ (relativeProj A).toBase ⁻¹ᵁ R) :
    V ≤ ⨆ r : {r : S.affineOpens // (r.1 : S.Opens) ≤ P ⊓ Q ⊓ R},
        (relativeProj A).toBase ⁻¹ᵁ (r.1.1 : S.Opens) := by
  refine le_trans (fun x hx ↦ ?_) (le_iSup_preimage_affine_le A (P ⊓ Q ⊓ R))
  exact ⟨⟨hP hx, hQ hx⟩, hR hx⟩

/-- The isomorphism `meetLoc` is `cmpNested` for `m ⊆ U` followed by the inverse of `cmpNested` for
`m ⊆ W`. -/
theorem meetLoc_eq (m : meetIndex W U) (hmW : (m.1.1 : S.Opens) ≤ W) (hmU : (m.1.1 : S.Opens) ≤ U) :
    meetLoc A W U hW hU n m
      = modelPair (cmpNested A (m.1.1 : S.Opens) U hmU m.1.2 hU n)
          (cmpNested A (m.1.1 : S.Opens) W hmW m.1.2 hW n) :=
  rfl

/-- The isomorphism `meetLoc` followed by `cmpNested` for `m ⊆ W` is `cmpNested` for `m ⊆ U`. -/
theorem isComposite_meetLoc (m : meetIndex W U) (hmW : (m.1.1 : S.Opens) ≤ W)
    (hmU : (m.1.1 : S.Opens) ≤ U) (V : (relativeProj A).scheme.Opens)
    (hV : V ≤ (relativeProj A).toBase ⁻¹ᵁ (m.1.1 : S.Opens)) :
    IsComposite (meetLoc A W U hW hU n m) (cmpNested A (m.1.1 : S.Opens) W hmW m.1.2 hW n)
      (cmpNested A (m.1.1 : S.Opens) U hmU m.1.2 hU n) V hV hV :=
  cast (congrArg (fun e : TopCat.Sheaf.LocalModuleEquiv
          (pushforwardVal ((relativeProj A).chart U hU) (twistingSheaf (A.grading U) n))
          (pushforwardVal ((relativeProj A).chart W hW) (twistingSheaf (A.grading W) n))
          ((relativeProj A).toBase ⁻¹ᵁ (m.1.1 : S.Opens)) ↦
        IsComposite e (cmpNested A (m.1.1 : S.Opens) W hmW m.1.2 hW n)
          (cmpNested A (m.1.1 : S.Opens) U hmU m.1.2 hU n) V hV hV)
      (meetLoc_eq A W U hW hU n m hmW hmU)).symm
    (isComposite_modelPair (cmpNested A (m.1.1 : S.Opens) U hmU m.1.2 hU n)
      (cmpNested A (m.1.1 : S.Opens) W hmW m.1.2 hW n) V hV)

/-- For affine opens `k ⊆ m ⊆ W ⊓ U`, the isomorphisms `meetLoc` for `m` and `k` are equal over `k`.
-/
theorem meetLoc_agreeOn_of_le (m k : meetIndex W U)
    (hmW : (m.1.1 : S.Opens) ≤ W) (hmU : (m.1.1 : S.Opens) ≤ U) (hkW : (k.1.1 : S.Opens) ≤ W)
    (hkU : (k.1.1 : S.Opens) ≤ U) (hkm : (k.1.1 : S.Opens) ≤ (m.1.1 : S.Opens))
    (V : (relativeProj A).scheme.Opens)
    (hVm : V ≤ (relativeProj A).toBase ⁻¹ᵁ (m.1.1 : S.Opens))
    (hVk : V ≤ (relativeProj A).toBase ⁻¹ᵁ (k.1.1 : S.Opens)) :
    AgreeOn (meetLoc A W U hW hU n m) (meetLoc A W U hW hU n k) V hVm hVk :=
  agreeOn_of_model (meetLoc A W U hW hU n k) (meetLoc A W U hW hU n m)
    (cmpNested A (k.1.1 : S.Opens) U hkU k.1.2 hU n)
    (cmpNested A (k.1.1 : S.Opens) W hkW k.1.2 hW n)
    (cmpNested A (m.1.1 : S.Opens) U hmU m.1.2 hU n)
    (cmpNested A (m.1.1 : S.Opens) W hmW m.1.2 hW n)
    (cmpNested A (k.1.1 : S.Opens) (m.1.1 : S.Opens) hkm k.1.2 m.1.2 n) V hVk hVm
    (isComposite_meetLoc A W U hW hU n k hkW hkU V hVk)
    (isComposite_meetLoc A W U hW hU n m hmW hmU V hVm)
    (ProjTwistCocycle.isComposite_cmpNested A n (k.1.1 : S.Opens)
      (m.1.1 : S.Opens) U hkm hmU hkU k.1.2 m.1.2 hU V hVk hVm)
    (ProjTwistCocycle.isComposite_cmpNested A n (k.1.1 : S.Opens)
      (m.1.1 : S.Opens) W hkm hmW hkW k.1.2 m.1.2 hW V hVk hVm)

/-- For affine opens `m, m' ⊆ W ⊓ U`, the isomorphisms `meetLoc` are equal over every open which
lies over both. -/
theorem meetLoc_agreeOn (m m' : meetIndex W U) (V : (relativeProj A).scheme.Opens)
    (hVm : V ≤ (relativeProj A).toBase ⁻¹ᵁ (m.1.1 : S.Opens))
    (hVm' : V ≤ (relativeProj A).toBase ⁻¹ᵁ (m'.1.1 : S.Opens)) :
    AgreeOn (meetLoc A W U hW hU n m) (meetLoc A W U hW hU n m') V hVm hVm' := by
  have key : ∀ (q : meetIndex W U) (r : meetIndex W U) (hrq : (r.1.1 : S.Opens) ≤ q.1.1)
      (V' : (relativeProj A).scheme.Opens)
      (hV'q : V' ≤ (relativeProj A).toBase ⁻¹ᵁ (q.1.1 : S.Opens))
      (hV'r : V' ≤ (relativeProj A).toBase ⁻¹ᵁ (r.1.1 : S.Opens)),
      AgreeOn (meetLoc A W U hW hU n q) (meetLoc A W U hW hU n r) V' hV'q hV'r :=
    fun q r hrq V' hV'q hV'r ↦
      meetLoc_agreeOn_of_le A W U hW hU n q r (q.2.trans inf_le_left)
        (q.2.trans inf_le_right) (hrq.trans (q.2.trans inf_le_left))
        (hrq.trans (q.2.trans inf_le_right)) hrq V' hV'q hV'r
  exact agreeOn_of_cover (isSheaf_pushChart A W hW n) (meetLoc A W U hW hU n m)
    (meetLoc A W U hW hU n m')
    (fun r : {r : S.affineOpens // (r.1 : S.Opens) ≤ (m.1.1 : S.Opens) ⊓ (m'.1.1 : S.Opens)} ↦
      (relativeProj A).toBase ⁻¹ᵁ (r.1.1 : S.Opens))
    (fun r V' hV'm hV'm' hV'r s' ↦
      (key m ⟨r.1, (r.2.trans inf_le_left).trans m.2⟩ (r.2.trans inf_le_left) V' hV'm hV'r s').trans
        (key m' ⟨r.1, (r.2.trans inf_le_left).trans m.2⟩ (r.2.trans inf_le_right) V' hV'm' hV'r
          s').symm)
    V hVm hVm' (le_iSup_preimage_inf A (m.1.1 : S.Opens) (m'.1.1 : S.Opens) V hVm hVm')

/-- For affine opens `W` and `U` of the base such that the inverse image of `W` is contained in that
of `U`, the isomorphism over `W` between the direct images of the `n`-th twists on `Proj A(U)` and
`Proj A(W)`. -/
def cmpGen (hpre : (relativeProj A).toBase ⁻¹ᵁ W ≤ (relativeProj A).toBase ⁻¹ᵁ U) :
    TopCat.Sheaf.LocalModuleEquiv
      (pushforwardVal ((relativeProj A).chart U hU) (twistingSheaf (A.grading U) n))
      (pushforwardVal ((relativeProj A).chart W hW) (twistingSheaf (A.grading W) n))
      ((relativeProj A).toBase ⁻¹ᵁ W) :=
  TopCat.Sheaf.LocalModuleEquiv.glueLE (isSheaf_pushChart A U hU n)
    (isSheaf_pushChart A W hW n) (meetLoc A W U hW hU n)
    (meetLoc_agreeOn A W U hW hU n) (le_iSup_preimage_inf A W U _ le_rfl hpre)

/-- Over an affine open `p ⊆ W ⊓ U`, the isomorphism `cmpGen` is `meetLoc`. -/
theorem cmpGen_agreeOn_meetLoc
   
    (hpre : (relativeProj A).toBase ⁻¹ᵁ W ≤ (relativeProj A).toBase ⁻¹ᵁ U)
    (p : S.affineOpens) (hpW : (p.1 : S.Opens) ≤ W)
    (hpU : (p.1 : S.Opens) ≤ U) (V : (relativeProj A).scheme.Opens)
    (hVW : V ≤ (relativeProj A).toBase ⁻¹ᵁ W)
    (hVp : V ≤ (relativeProj A).toBase ⁻¹ᵁ (p.1 : S.Opens)) :
    AgreeOn (cmpGen A W U hW hU n hpre) (meetLoc A W U hW hU n ⟨p, le_inf hpW hpU⟩)
      V hVW hVp :=
  fun s ↦ TopCat.Sheaf.LocalModuleEquiv.glueLE_app_of_le (isSheaf_pushChart A U hU n)
    (isSheaf_pushChart A W hW n) (meetLoc A W U hW hU n)
    (meetLoc_agreeOn A W U hW hU n) (le_iSup_preimage_inf A W U _ le_rfl hpre)
    (i := ⟨p, le_inf hpW hpU⟩) hVW hVp s

end Glue

/-! ### The glued twist -/

/-- Over an affine open `p ⊆ W ⊓ U`, `cmpGen` followed by `cmpNested` for `p ⊆ W` is `cmpNested` for
`p ⊆ U`. -/
private theorem isComposite_cmpGen (W U : S.Opens) (hW : IsAffineOpen W) (hU : IsAffineOpen U)
    (n : ℤ)
    (hpre : (relativeProj A).toBase ⁻¹ᵁ W ≤ (relativeProj A).toBase ⁻¹ᵁ U)
    (p : S.affineOpens) (hpW : (p.1 : S.Opens) ≤ W)
    (hpU : (p.1 : S.Opens) ≤ U) (V : (relativeProj A).scheme.Opens)
    (hVW : V ≤ (relativeProj A).toBase ⁻¹ᵁ W)
    (hVp : V ≤ (relativeProj A).toBase ⁻¹ᵁ (p.1 : S.Opens)) :
    IsComposite (cmpGen A W U hW hU n hpre) (cmpNested A (p.1 : S.Opens) W hpW p.2 hW n)
      (cmpNested A (p.1 : S.Opens) U hpU p.2 hU n) V hVp hVW :=
  isComposite_of_agreeOn _ (meetLoc A W U hW hU n ⟨p, le_inf hpW hpU⟩) _ _ V hVp hVW hVp
    (cmpGen_agreeOn_meetLoc A W U hW hU n hpre p hpW hpU V hVW hVp)
    (isComposite_meetLoc A W U hW hU n ⟨p, le_inf hpW hpU⟩ hpW hpU V hVp)

/-- The isomorphisms `cmpGen` satisfy the cocycle condition for three affine opens with nested
inverse images. -/
theorem cmpGen_comp (n : ℤ) (W W' U : S.Opens)
    (hW : IsAffineOpen W) (hW' : IsAffineOpen W') (hU : IsAffineOpen U)
    (hWW' : (relativeProj A).toBase ⁻¹ᵁ W ≤ (relativeProj A).toBase ⁻¹ᵁ W')
    (hW'U : (relativeProj A).toBase ⁻¹ᵁ W' ≤ (relativeProj A).toBase ⁻¹ᵁ U)
    (hWU : (relativeProj A).toBase ⁻¹ᵁ W ≤ (relativeProj A).toBase ⁻¹ᵁ U)
    (V : (relativeProj A).scheme.Opens) (hV : V ≤ (relativeProj A).toBase ⁻¹ᵁ W)
    (hV' : V ≤ (relativeProj A).toBase ⁻¹ᵁ W') :
    IsComposite (cmpGen A W' U hW' hU n hW'U) (cmpGen A W W' hW hW' n hWW')
      (cmpGen A W U hW hU n hWU) V hV hV' := by
  refine isComposite_of_cover (isSheaf_pushChart A W hW n) (cmpGen A W' U hW' hU n hW'U)
    (cmpGen A W W' hW hW' n hWW') (cmpGen A W U hW hU n hWU)
    (fun r : {r : S.affineOpens // (r.1 : S.Opens) ≤ W ⊓ W' ⊓ U} ↦
      (relativeProj A).toBase ⁻¹ᵁ (r.1.1 : S.Opens))
    (fun r V₀ hV₀ hV₁ hV₀r ↦ ?_) V hV hV'
    (le_iSup_preimage_inf₃ A W W' U V hV hV' (hV'.trans hW'U))
  have hrW : (r.1.1 : S.Opens) ≤ W := r.2.trans (inf_le_left.trans inf_le_left)
  have hrW' : (r.1.1 : S.Opens) ≤ W' := r.2.trans (inf_le_left.trans inf_le_right)
  have hrU : (r.1.1 : S.Opens) ≤ U := r.2.trans inf_le_right
  exact isComposite_of_model (cmpGen A W' U hW' hU n hW'U)
    (cmpGen A W W' hW hW' n hWW') (cmpGen A W U hW hU n hWU)
    (cmpNested A (r.1.1 : S.Opens) U hrU r.1.2 hU n)
    (cmpNested A (r.1.1 : S.Opens) W' hrW' r.1.2 hW' n)
    (cmpNested A (r.1.1 : S.Opens) W hrW r.1.2 hW n) V₀ hV₀ hV₁ hV₀r
    (isComposite_cmpGen A W' U hW' hU n hW'U r.1 hrW' hrU V₀ hV₁ hV₀r)
    (isComposite_cmpGen A W W' hW hW' n hWW' r.1 hrW hrW' V₀ hV₀ hV₀r)
    (isComposite_cmpGen A W U hW hU n hWU r.1 hrW hrU V₀ hV₀ hV₀r)

/-- The glueing data of the `n`-th twists on the `Proj A(U)`, for `U` affine. -/
def modelData (n : ℤ) :
    ModelData (relativeProj A).scheme
      (fun i : S.affineOpens ↦ (relativeProj A).toBase ⁻¹ᵁ (i.1 : S.Opens)) where
  chart i := AlgebraicGeometry.Proj (A.grading (i.1 : S.Opens))
  hom i := (relativeProj A).chart (i.1 : S.Opens) i.2
  sheaf i := twistingSheaf (A.grading (i.1 : S.Opens)) n
  κ := S.affineOpens
  L k := (relativeProj A).toBase ⁻¹ᵁ (k.1 : S.Opens)
  isRefinedBy_chartOpen i :=
    isRefinedBy_preimage_affineOpens (relativeProj A).toBase (i.1 : S.Opens)
  isRefinedBy_inf k k' := isRefinedBy_inf_preimage_affineOpens (relativeProj A).toBase k k'
  model k := pushforwardVal ((relativeProj A).chart (k.1 : S.Opens) k.2)
    (twistingSheaf (A.grading (k.1 : S.Opens)) n)
  cmp k i hi := cmpGen A (k.1 : S.Opens) (i.1 : S.Opens) k.2 i.2 n hi
  modelTrans k k' hkk' := cmpGen A (k.1 : S.Opens) (k'.1 : S.Opens) k.2 k'.2 n hkk'
  cmp_modelTrans k k' hkk' i hi V hV :=
    cmpGen_comp A n (k.1 : S.Opens) (k'.1 : S.Opens) (i.1 : S.Opens) k.2 k'.2 i.2 hkk' hi
      (hkk'.trans hi) V hV (hV.trans hkk')

/-- The module on the relative `Proj` obtained by glueing the `n`-th twists on the `Proj A(U)`. -/
def gluedTwist (n : ℤ) : (relativeProj A).scheme.Modules :=
  (modelData A n).glued

/-- The restriction of the glued twist to `Proj A(U)` is the `n`-th twist. -/
def chartIso (n : ℤ) (i : S.affineOpens) [hchart : IsOpenImmersion ((modelData A n).hom i)] :
    Scheme.Modules.restrict (modelData A n).glued ((modelData A n).hom i)
      ≅ (modelData A n).sheaf i :=
  ModelData.chartIso (modelData A n) i (hom_isOpenImmersion := hchart)
    (RelativeProjTwistGlue.chart_image_top (relativeProj A) (i.1 : S.Opens) i.2).le

end DCAG.AlgebraicGeometry.ChartTransRelativeProj

end

/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/AffineVanishing/UpperBounds.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings and proofs.
-/
module

public import Preliminaries.CohomologyOfSheaves.Cech.AlternatingCochainGroups
public import Preliminaries.CohomologyOfSheaves.DerivedFunctors.BoundedBelowComparison
public import Preliminaries.DerivedCategories.OperationsOnFullSubcategories
public import Preliminaries.Injectives.DerivedCategory.ProductsAndCoproducts
public import SchemeTheory.CohomologyOfSchemes.Duality.SpaltensteinCriterion.QuasicoherentTruncationConvergence
public import SchemeTheory.Schemes.RelativeMayerVietoris.Restriction
import Mathlib.Algebra.Category.ModuleCat.Sheaf.LocallyFree

/-!
# Upper bounds for the cohomology of a right derived functor

Let `X` be a scheme, `F` an additive functor on `𝒪_X`-modules that commutes with countable products,
and `RF` a right derived functor of `F` on `D(𝒪_X)`. Suppose that `Rᵖ F` vanishes on quasi-coherent
modules for `p ≥ N`. If `E` has quasi-coherent cohomology and lies in degrees `≤ b`, then `RF(E)`
lies in degrees `≤ b + N - 1`.

## Main definitions

* `DCAG.DerivedLimit.truncGETowerCone`: the morphism `E ⟶ ∏ₙ τ_{≥ -n} E`.

## Main results

* `DCAG.SmallDerivedCategory.isLE_obj_of_isGE_of_isLE`: the bound for a bounded object, for an
  exact functor on the derived category of an abelian category.
* `AlgebraicGeometry.isDerivedLimit_truncGETower`: an object of `D(𝒪_X)` with quasi-coherent
  cohomology is the derived limit of its truncations `τ_{≥ -n} E`.
* `AlgebraicGeometry.isLE_rightDerivedFunctor_obj_of_isZero_rightDerivedPlus`: the bound for
  `RF(E)`.
* `isIso_homologyFunctor_map_rightDerivedFunctor_truncGEπ_of_isZero_rightDerivedPlus`: the map
  `Hⁱ(RF(E)) ⟶ Hⁱ(RF(τ_{≥ b - N + 1} E))` is an isomorphism for `i ≥ b`.

## References

* [Stacks Project, Tag 08D4](https://stacks.math.columbia.edu/tag/08D4)
* [Stacks Project, Tag 08D3](https://stacks.math.columbia.edu/tag/08D3)
* [Stacks Project, Tag 08U1](https://stacks.math.columbia.edu/tag/08U1)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

universe u

namespace CategoryTheory.Pretriangulated

/-- If `K` is a derived limit of the tower `F` and `K ≅ K'`, then `K'` is a derived limit of `F`. -/
theorem isDerivedLimit_of_iso {D : Type*} [Category D] [HasZeroObject D] [HasShift D ℤ]
    [Preadditive D] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
    (F : ℕᵒᵖ ⥤ D) [HasProduct fun n : ℕ ↦ F.obj ⟨n⟩] {K K' : D}
    (hK : IsDerivedLimit F K) (e : K ≅ K') : IsDerivedLimit F K' := by
  obtain ⟨p, δ, h⟩ := hK
  refine ⟨e.inv ≫ p, δ ≫ (shiftFunctor D (1 : ℤ)).map e.hom, ?_⟩
  let T := Triangle.mk p
    (Pi.lift fun n : ℕ ↦ Pi.π (fun n : ℕ ↦ F.obj ⟨n⟩) n -
      Pi.π (fun n : ℕ ↦ F.obj ⟨n⟩) (n + 1) ≫ F.map (homOfLE (Nat.le_succ n)).op) δ
  let T' := Triangle.mk (e.inv ≫ p)
    (Pi.lift fun n : ℕ ↦ Pi.π (fun n : ℕ ↦ F.obj ⟨n⟩) n -
      Pi.π (fun n : ℕ ↦ F.obj ⟨n⟩) (n + 1) ≫ F.map (homOfLE (Nat.le_succ n)).op)
    (δ ≫ (shiftFunctor D (1 : ℤ)).map e.hom)
  exact isomorphic_distinguished T h T'
    (Triangle.isoMk _ _ e.symm (Iso.refl _) (Iso.refl _)
      (by simp [T, T']) (by simp [T, T']) (by simp [T, T']))

end CategoryTheory.Pretriangulated

namespace DCAG.DerivedLimit

variable {A : Type*} [Category A] [Abelian A] [HasDerivedCategory A]

/-- The composition of `E ⟶ τ_{≥ -(n+1)} E` with the transition map `τ_{≥ -(n+1)} E ⟶ τ_{≥ -n} E` of
the truncation tower is `E ⟶ τ_{≥ -n} E`. -/
theorem truncGEπ_comp_truncGETower_map (E : DerivedCategory A) (n : ℕ) :
    (DerivedCategory.TStructure.t.truncGEπ (-((n + 1 : ℕ) : ℤ))).app E ≫
        (truncGETower A E).map (homOfLE (Nat.le_succ n)).op =
      (DerivedCategory.TStructure.t.truncGEπ (-(n : ℤ))).app E := by
  rw [truncGETower_map_homOfLE_succ]
  exact DerivedCategory.TStructure.t.π_natTransTruncGEOfLE_app _ _ (by lia) E

variable (E : DerivedCategory A) [HasProduct fun n : ℕ ↦ (truncGETower A E).obj ⟨n⟩]

/-- The morphism `E ⟶ ∏ₙ τ_{≥ -n} E` whose components are the truncation morphisms. -/
def truncGETowerCone : E ⟶ ∏ᶜ fun n : ℕ ↦ (truncGETower A E).obj ⟨n⟩ :=
  Pi.lift fun n ↦ (DerivedCategory.TStructure.t.truncGEπ (-(n : ℤ))).app E

/-- The `n`-th component of `E ⟶ ∏ₙ τ_{≥ -n} E` is the truncation morphism `E ⟶ τ_{≥ -n} E`. -/
@[reassoc (attr := simp)]
theorem truncGETowerCone_comp_π (n : ℕ) :
    truncGETowerCone E ≫ Pi.π (fun n : ℕ ↦ (truncGETower A E).obj ⟨n⟩) n =
      (DerivedCategory.TStructure.t.truncGEπ (-(n : ℤ))).app E :=
  Pi.lift_comp_π _ n

/-- The composition of `E ⟶ ∏ₙ τ_{≥ -n} E` with the difference of the identity and the shift along
the transition maps is zero. -/
theorem truncGETowerCone_comp_diff :
    truncGETowerCone E ≫ (Pi.lift fun n : ℕ ↦
        Pi.π (fun n : ℕ ↦ (truncGETower A E).obj ⟨n⟩) n -
          Pi.π (fun n : ℕ ↦ (truncGETower A E).obj ⟨n⟩) (n + 1) ≫
            (truncGETower A E).map (homOfLE (Nat.le_succ n)).op) = 0 := by
  refine Pi.hom_ext _ _ fun n ↦ ?_
  rw [zero_comp, Category.assoc, Pi.lift_comp_π, Preadditive.comp_sub, truncGETowerCone_comp_π,
    truncGETowerCone_comp_π_assoc]
  exact sub_eq_zero_of_eq (truncGEπ_comp_truncGETower_map E n).symm

end DCAG.DerivedLimit

namespace DCAG.SmallDerivedCategory

/-! ### The canonical truncations and an object property -/

section Truncation

variable {A : Type*} [Category A] [Abelian A] [HasDerivedCategory A]

variable (P : ObjectProperty A) [P.IsClosedUnderIsomorphisms] [P.ContainsZero]

/-- If all cohomology objects of `E` satisfy `P`, then so do those of `τ_{≤ a} E`. -/
theorem prop_homologyFunctor_truncLE_obj (E : DerivedCategory A)
    (hE : ∀ i, P ((DerivedCategory.homologyFunctor A i).obj E)) (a i : ℤ) :
    P ((DerivedCategory.homologyFunctor A i).obj
      ((DerivedCategory.TStructure.t.truncLE a).obj E)) := by
  by_cases hi : i ≤ a
  · have := DerivedCategory.isIso_homologyMap_truncLEι_app a i hi E
    exact P.prop_of_iso (asIso ((DerivedCategory.homologyFunctor A i).map
      ((DerivedCategory.TStructure.t.truncLEι a).app E))).symm (hE i)
  · exact P.prop_of_isZero (DerivedCategory.isZero_of_isLE _ a i (by lia))

/-- If all cohomology objects of `E` satisfy `P`, then so do those of `τ_{≥ a} E`. -/
theorem prop_homologyFunctor_truncGE_obj (E : DerivedCategory A)
    (hE : ∀ i, P ((DerivedCategory.homologyFunctor A i).obj E)) (a i : ℤ) :
    P ((DerivedCategory.homologyFunctor A i).obj
      ((DerivedCategory.TStructure.t.truncGE a).obj E)) := by
  by_cases hi : a ≤ i
  · have := DerivedCategory.isIso_homologyMap_truncGEπ_app a i hi E
    exact P.prop_of_iso (asIso ((DerivedCategory.homologyFunctor A i).map
      ((DerivedCategory.TStructure.t.truncGEπ a).app E))) (hE i)
  · exact P.prop_of_isZero (DerivedCategory.isZero_of_isGE _ a i (by lia))

end Truncation

/-! ### The upper bound on a single module and on a bounded object -/

section Single

variable {A B : Type*} [Category A] [Category B] [Abelian A] [Abelian B]
  [HasDerivedCategory A] [HasDerivedCategory B] [EnoughInjectives A]
  (F : A ⥤ B) [F.Additive]
  (R : DerivedCategory A ⥤ DerivedCategory B) [R.CommShift ℤ]
  (β : F.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh ⟶
    DerivedCategory.Qh ⋙ R)
  (hcomp : ∀ I : CochainComplex A ℤ, I.IsKInjective →
    IsIso (β.app ((HomotopyCategory.quotient A (ComplexShape.up ℤ)).obj I)))

include hcomp in
/-- Let `R` be a functor on `D(A)` that is computed by K-injective complexes and extends `F`. If
`Rᵖ F(M) = 0` for `p > d`, then `R` maps `M`, placed in degree `n`, to an object in degrees
`≤ n + d`. -/
theorem isLE_obj_singleFunctor_obj (M : A) (d : ℤ)
    (hM : ∀ p : ℤ, d < p → IsZero ((F.rightDerivedPlus p).obj M)) (n : ℤ) :
    (R.obj ((DerivedCategory.singleFunctor A n).obj M)).IsLE (n + d) := by
  obtain ⟨e⟩ := CategoryTheory.Functor.nonempty_obj_iso_rightDerivedFunctorPlus
    F R β hcomp ((DerivedCategory.Plus.singleFunctor A 0).obj M) 0
    (inferInstanceAs (((DerivedCategory.singleFunctor A 0).obj M).IsGE 0))
  have hzero : (R.obj ((DerivedCategory.singleFunctor A 0).obj M)).IsLE d :=
    (DerivedCategory.isLE_iff _ d).2 fun p hp ↦
      (hM p hp).of_iso ((DerivedCategory.homologyFunctor B p).mapIso e)
  have : DerivedCategory.TStructure.t.IsLE ((R ⋙ shiftFunctor (DerivedCategory B) (-n)).obj
      ((DerivedCategory.singleFunctor A 0).obj M)) (n + d) :=
    DerivedCategory.TStructure.t.isLE_shift
      (R.obj ((DerivedCategory.singleFunctor A 0).obj M)) d (-n) (n + d) (by lia)
  exact DerivedCategory.TStructure.t.isLE_of_iso
    (((R.commShiftIso (-n)).app ((DerivedCategory.singleFunctor A 0).obj M)).symm ≪≫
      R.mapIso (((DerivedCategory.singleFunctors A).shiftIso (-n) n 0 (by lia)).app M))
    (n + d)

end Single

section Bounded

variable {A B : Type*} [Category A] [Category B] [Abelian A] [Abelian B]
  [HasDerivedCategory A] [HasDerivedCategory B]
  (P : ObjectProperty A) [P.IsClosedUnderIsomorphisms] [P.ContainsZero]
  (R : DerivedCategory A ⥤ DerivedCategory B) [R.CommShift ℤ] [R.IsTriangulated]
  (d : ℤ)
  (hSingle : ∀ M, P M → ∀ n : ℤ,
    (R.obj ((DerivedCategory.singleFunctor A n).obj M)).IsLE (n + d))

omit [P.ContainsZero] [R.CommShift ℤ] [R.IsTriangulated] in
include hSingle in
/-- Suppose that `R` maps the objects of `P`, placed in degree `n`, to objects in degrees `≤ n + d`.
If `E` lies in degree `b` and its cohomology satisfies `P`, then `R(E)` lies in degrees `≤ b + d`.
-/
theorem isLE_obj_of_isGE_of_isLE_self (E : DerivedCategory A)
    (hE : ∀ i, P ((DerivedCategory.homologyFunctor A i).obj E))
    (b : ℤ) [E.IsGE b] [E.IsLE b] : (R.obj E).IsLE (b + d) := by
  obtain ⟨M, ⟨e⟩⟩ := E.exists_iso_singleFunctor_obj_of_isGE_of_isLE b
  have hM : P M := P.prop_of_iso
    ((DerivedCategory.homologyFunctor A b).mapIso e ≪≫
      (DerivedCategory.singleFunctorCompHomologyFunctorIso A b).app M) (hE b)
  have := hSingle M hM b
  exact DerivedCategory.TStructure.t.isLE_of_iso (R.mapIso e.symm) (b + d)

/-- If `R(τ_{≤ b-1} E)` lies in degrees `≤ c`, where `c ≥ b + d`, then so does `R(E)`. -/
private theorem isLE_obj_of_isLE_obj_truncLE
    (hSingle : ∀ M, P M → ∀ n : ℤ,
      (R.obj ((DerivedCategory.singleFunctor A n).obj M)).IsLE (n + d))
    (E : DerivedCategory A) (hE : ∀ i, P ((DerivedCategory.homologyFunctor A i).obj E))
    (b c : ℤ) (hc : b + d ≤ c) [E.IsLE b]
    (h₁ : (R.obj ((DerivedCategory.TStructure.t.truncLE (b - 1)).obj E)).IsLE c) :
    (R.obj E).IsLE c := by
  have h₃ := isLE_obj_of_isGE_of_isLE_self P R d hSingle
    ((DerivedCategory.TStructure.t.truncGE b).obj E) (prop_homologyFunctor_truncGE_obj P E hE b) b
  have h₃' := DerivedCategory.TStructure.t.isLE_of_le
    (R.obj ((DerivedCategory.TStructure.t.truncGE b).obj E)) (b + d) c hc
  exact DerivedCategory.TStructure.t.isLE₂
    (R.mapTriangle.obj ((DerivedCategory.TStructure.t.triangleLEGE (b - 1) b (by lia)).obj E))
    (R.map_distinguished _
      (DerivedCategory.TStructure.t.triangleLEGE_distinguished (b - 1) b (by lia) E)) c h₁ h₃'

include hSingle in
/-- Suppose that `R` maps the objects of `P`, placed in degree `n`, to objects in degrees `≤ n + d`.
If `E` lies in degrees `[a, b]` and its cohomology satisfies `P`, then `R(E)` lies in degrees `≤ b +
d`. -/
@[sga "6 I 2.13" "special case"]
theorem isLE_obj_of_isGE_of_isLE (E : DerivedCategory A)
    (hE : ∀ i, P ((DerivedCategory.homologyFunctor A i).obj E))
    (a b : ℤ) [E.IsGE a] [E.IsLE b] : (R.obj E).IsLE (b + d) := by
  obtain ⟨m, hab⟩ : ∃ m : ℕ, b < a + m := ⟨(b - a + 1).toNat, by lia⟩
  induction m generalizing E b with
  | zero =>
      have hz : IsZero E := (IsZero.iff_id_eq_zero E).2
        (DerivedCategory.TStructure.t.zero (𝟙 E) b a (by lia))
      exact DerivedCategory.TStructure.t.isLE_of_iso (R.map_isZero hz).isoZero.symm (b + d)
  | succ m ih =>
      have h₁ := ih _ (prop_homologyFunctor_truncLE_obj P E hE (b - 1)) (b - 1) (by lia)
      exact isLE_obj_of_isLE_obj_truncLE P R d hSingle E hE b (b + d) le_rfl
        (DerivedCategory.TStructure.t.isLE_of_le _ (b - 1 + d) (b + d) (by lia))

end Bounded

/-! ### The upper bound at a derived limit -/

section Products

variable {B : Type*} [Category B] [Abelian B] [HasDerivedCategory B]
  [HasProductsOfShape ℕ B] [HasExactLimitsOfShape (Discrete ℕ) B]
  [HasProductsOfShape ℕ (DerivedCategory B)]

/-- A countable product of objects in degrees `≤ b` lies in degrees `≤ b`, if countable products are
exact in `B`. -/
theorem isLE_pi (E : ℕ → DerivedCategory B) (b : ℤ) (hE : ∀ n, (E n).IsLE b) :
    (∏ᶜ E).IsLE b := by
  refine (DerivedCategory.isLE_iff _ b).2 fun i hi ↦ ?_
  have := DerivedCategory.isIso_piComparison_homologyFunctor E i
  refine IsZero.of_iso ((IsZero.iff_id_eq_zero _).2 (Pi.hom_ext _ _ fun n ↦ ?_))
    (asIso (piComparison (DerivedCategory.homologyFunctor B i) E))
  exact (DerivedCategory.isZero_of_isLE (E n) b i hi).eq_of_tgt _ _

/-- A derived limit of a tower of objects in degrees `≤ b` lies in degrees `≤ b + 1`, if countable
products are exact in `B`. -/
theorem isLE_of_isDerivedLimit (E : ℕᵒᵖ ⥤ DerivedCategory B) (L : DerivedCategory B)
    (hL : IsDerivedLimit E L) (b : ℤ) (hE : ∀ n : ℕ, (E.obj ⟨n⟩).IsLE b) :
    L.IsLE (b + 1) := by
  obtain ⟨p, δ, hT⟩ := hL
  have hp := isLE_pi (fun n : ℕ ↦ E.obj ⟨n⟩) b hE
  let T := Triangle.mk p (Pi.lift fun n : ℕ ↦
    Pi.π (fun n : ℕ ↦ E.obj ⟨n⟩) n -
      Pi.π (fun n : ℕ ↦ E.obj ⟨n⟩) (n + 1) ≫ E.map (homOfLE (Nat.le_succ n)).op) δ
  have hshift : ((∏ᶜ fun n : ℕ ↦ E.obj ⟨n⟩)⟦(-1 : ℤ)⟧).IsLE (b + 1) :=
    DerivedCategory.TStructure.t.isLE_shift _ b (-1) (b + 1) (by lia)
  exact DerivedCategory.TStructure.t.isLE₂ T.invRotate (inv_rot_of_distTriang T hT) (b + 1)
    hshift (DerivedCategory.TStructure.t.isLE_of_le (∏ᶜ fun n : ℕ ↦ E.obj ⟨n⟩) b (b + 1) (by lia))

/-- Suppose that `R` maps the objects of `P`, placed in degree `n`, to objects in degrees `≤ n + d`.
If `E` lies in degrees `≤ b`, its cohomology satisfies `P`, and `R(τ_{≤ b-1} E)` is a derived limit
of the objects `R(τ_{≥ -n} τ_{≤ b-1} E)`, then `R(E)` lies in degrees `≤ b + d`. -/
private theorem isLE_obj_of_isDerivedLimit {A : Type*} [Category* A] [Abelian A]
    [HasDerivedCategory A] (P : ObjectProperty A) [P.IsClosedUnderIsomorphisms] [P.ContainsZero]
    (R : DerivedCategory A ⥤ DerivedCategory B) [R.CommShift ℤ] [R.IsTriangulated] (d : ℤ)
    (hSingle : ∀ M, P M → ∀ n : ℤ,
      (R.obj ((DerivedCategory.singleFunctor A n).obj M)).IsLE (n + d))
    (E : DerivedCategory A) (hE : ∀ i, P ((DerivedCategory.homologyFunctor A i).obj E))
    (b : ℤ) [E.IsLE b]
    (hR : IsDerivedLimit (DCAG.DerivedLimit.truncGETower A
      ((DerivedCategory.TStructure.t.truncLE (b - 1)).obj E) ⋙ R)
      (R.obj ((DerivedCategory.TStructure.t.truncLE (b - 1)).obj E))) :
    (R.obj E).IsLE (b + d) := by
  have h := isLE_of_isDerivedLimit _ _ hR (b - 1 + d) fun n ↦
    isLE_obj_of_isGE_of_isLE P R d hSingle
      ((DerivedCategory.TStructure.t.truncGE (-(n : ℤ))).obj
        ((DerivedCategory.TStructure.t.truncLE (b - 1)).obj E))
      (prop_homologyFunctor_truncGE_obj P _
        (prop_homologyFunctor_truncLE_obj P E hE (b - 1)) (-(n : ℤ))) (-(n : ℤ)) (b - 1)
  exact isLE_obj_of_isLE_obj_truncLE P R d hSingle E hE b (b + d) le_rfl
    (DerivedCategory.TStructure.t.isLE_of_le _ (b - 1 + d + 1) (b + d) (by lia))

end Products

end DCAG.SmallDerivedCategory

/-! ### Complexes of modules on a scheme with quasi-coherent cohomology -/

namespace AlgebraicGeometry

open DCAG.DerivedLimit DCAG.SmallDerivedCategory

attribute [local instance] HasDerivedCategory.standard

/-- The zero module on a scheme is quasi-coherent. -/
theorem containsZero_isQuasicoherent (X : Scheme.{u}) :
    (SheafOfModules.isQuasicoherent X.ringCatSheaf).ContainsZero := by
  refine ⟨SheafOfModules.free (R := X.ringCatSheaf) (PEmpty : Type u), ?_, inferInstance⟩
  rw [IsZero.iff_id_eq_zero]
  exact Sigma.hom_ext _ _ (fun n ↦ n.elim)

open scoped ZeroObject in
/-- The zero module on a scheme is quasi-coherent. -/
theorem isQuasicoherent_zero (X : Scheme.{u}) : (0 : X.Modules).IsQuasicoherent :=
  have := containsZero_isQuasicoherent X
  (SheafOfModules.isQuasicoherent X.ringCatSheaf).prop_of_isZero (isZero_zero X.Modules)

/-- An object of `D(𝒪_X)` with quasi-coherent cohomology is a derived limit of its truncations
`τ_{≥ -n} E` ([Stacks, Tag 08D3]). -/
theorem isDerivedLimit_truncGETower (X : Scheme.{u})
    (E : DerivedCategory (SheafOfModules.{u} X.ringCatSheaf))
    (hE : ∀ i : ℤ, ((DerivedCategory.homologyFunctor
      (SheafOfModules.{u} X.ringCatSheaf) i).obj E).IsQuasicoherent) :
    IsDerivedLimit (truncGETower (SheafOfModules.{u} X.ringCatSheaf) E) E := by
  obtain ⟨hprod, L, hL⟩ :=
    DerivedCategory.exists_isDerivedLimit_of_forall_isGE
      (truncGETower (SheafOfModules.{u} X.ringCatSheaf) E)
      (fun n ↦ ⟨-(n : ℤ), by
        rw [truncGETower_obj]
        infer_instance⟩)
  obtain ⟨p, δ, hT⟩ := hL
  obtain ⟨c, hc⟩ := (Triangle.mk p _ δ).coyoneda_exact₂ hT
    (truncGETowerCone E) (truncGETowerCone_comp_diff E)
  change truncGETowerCone E = c ≫ p at hc
  have hciso : IsIso c := isIso_to_isDerivedLimit_truncGETower X E hE L c p δ hT
    (fun n ↦ by rw [← Category.assoc, ← hc]; exact truncGETowerCone_comp_π E n)
  exact isDerivedLimit_of_iso _ ⟨p, δ, hT⟩ (asIso c).symm

section Bounds

variable (X : Scheme.{u}) {B : Type*} [Category B] [Abelian B] [HasDerivedCategory B]
  [HasProductsOfShape ℕ B] [HasExactLimitsOfShape (Discrete ℕ) B]
  (F : SheafOfModules.{u} X.ringCatSheaf ⥤ B) [F.Additive]
  [PreservesLimitsOfShape (Discrete ℕ) F]
  (RF : DerivedCategory (SheafOfModules.{u} X.ringCatSheaf) ⥤ DerivedCategory B)
  (alpha : F.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh ⟶
    DerivedCategory.Qh ⋙ RF)
  [RF.IsRightDerivedFunctor alpha
    (HomotopyCategory.quasiIso (SheafOfModules.{u} X.ringCatSheaf) (ComplexShape.up ℤ))]

include F alpha in
/-- Let `F` be an additive functor on the `𝒪_X`-modules of a scheme that commutes with countable
products, and `RF` a right derived functor of `F` on `D(𝒪_X)`. Suppose that `Rᵖ F` vanishes on
quasi-coherent modules for `p ≥ N`. If `E` has quasi-coherent cohomology and lies in degrees `≤ b`,
then `RF(E)` lies in degrees `≤ b + N - 1`. -/
@[stacks 08D4 "part (3), upper bound"]
theorem isLE_rightDerivedFunctor_obj_of_isZero_rightDerivedPlus (N : ℕ)
    (hRF : ∀ M : SheafOfModules.{u} X.ringCatSheaf, M.IsQuasicoherent →
      ∀ p : ℤ, (N : ℤ) ≤ p → IsZero ((F.rightDerivedPlus p).obj M))
    (E : DerivedCategory (SheafOfModules.{u} X.ringCatSheaf))
    (hcoh : ∀ i : ℤ, ((DerivedCategory.homologyFunctor
      (SheafOfModules.{u} X.ringCatSheaf) i).obj E).IsQuasicoherent)
    (b : ℤ) (hE : E.IsLE b) : (RF.obj E).IsLE (b + (N : ℤ) - 1) := by
  have hP := containsZero_isQuasicoherent X
  let _ := Functor.IsRightDerivedFunctor.commShift RF alpha
    (HomotopyCategory.quasiIso (SheafOfModules.{u} X.ringCatSheaf) (ComplexShape.up ℤ)) ℤ
  have := DCAG.Injectives.rightDerivedFunctor_isTriangulated F RF alpha
  have hcomp := CategoryTheory.Functor.isIso_app_quotient_obj_of_isKInjective
    F RF alpha (DCAG.Injectives.exists_quasiIso_isKInjective_of_isGrothendieckAbelian _)
  have : HasProductsOfShape ℕ (DerivedCategory B) :=
    DerivedCategory.hasProductsOfShape_nat
  have hSingle : ∀ M : SheafOfModules.{u} X.ringCatSheaf,
      SheafOfModules.isQuasicoherent X.ringCatSheaf M → ∀ n : ℤ,
      (RF.obj ((DerivedCategory.singleFunctor
        (SheafOfModules.{u} X.ringCatSheaf) n).obj M)).IsLE (n + ((N : ℤ) - 1)) :=
    fun M hM n ↦ isLE_obj_singleFunctor_obj F RF alpha hcomp M ((N : ℤ) - 1)
      (fun p hp ↦ hRF M hM p (by lia)) n
  obtain ⟨p, hp⟩ := isDerivedLimit_truncGETower X _
    (prop_homologyFunctor_truncLE_obj (SheafOfModules.isQuasicoherent X.ringCatSheaf)
      E hcoh (b - 1))
  obtain ⟨_, δ, hδ⟩ := DCAG.Injectives.isDerivedLimit_map_rightDerivedFunctor F RF alpha _ _ p hp
  rw [add_sub_assoc]
  exact isLE_obj_of_isDerivedLimit (SheafOfModules.isQuasicoherent X.ringCatSheaf) RF
    ((N : ℤ) - 1) hSingle E hcoh b ⟨_, δ, hδ⟩

include F alpha in
/-- In the situation of
`AlgebraicGeometry.isLE_rightDerivedFunctor_obj_of_isZero_rightDerivedPlus`, the map
`Hⁱ(RF(E)) ⟶ Hⁱ(RF(τ_{≥ b - N + 1} E))` is an isomorphism for `i ≥ b`. -/
@[stacks 08D4 "part (2)"]
theorem isIso_homologyFunctor_map_rightDerivedFunctor_truncGEπ_of_isZero_rightDerivedPlus
    (N : ℕ)
    (hRF : ∀ M : SheafOfModules.{u} X.ringCatSheaf, M.IsQuasicoherent →
      ∀ p : ℤ, (N : ℤ) ≤ p → IsZero ((F.rightDerivedPlus p).obj M))
    (E : DerivedCategory (SheafOfModules.{u} X.ringCatSheaf))
    (hE : ∀ i : ℤ, ((DerivedCategory.homologyFunctor
      (SheafOfModules.{u} X.ringCatSheaf) i).obj E).IsQuasicoherent)
    (b i : ℤ) (hi : b ≤ i) :
    IsIso ((DerivedCategory.homologyFunctor B i).map
      (RF.map ((DerivedCategory.TStructure.t.truncGEπ (b - (N : ℤ) + 1)).app E))) := by
  have hP := containsZero_isQuasicoherent X
  let _ := Functor.IsRightDerivedFunctor.commShift RF alpha
    (HomotopyCategory.quasiIso (SheafOfModules.{u} X.ringCatSheaf) (ComplexShape.up ℤ)) ℤ
  have := DCAG.Injectives.rightDerivedFunctor_isTriangulated F RF alpha
  have h := isLE_rightDerivedFunctor_obj_of_isZero_rightDerivedPlus X F RF alpha N hRF _
    (prop_homologyFunctor_truncLE_obj (SheafOfModules.isQuasicoherent X.ringCatSheaf)
      E hE (b - N)) (b - N) inferInstance
  exact DerivedCategory.isIso_homologyMap_mor₂_of_isLE₁ _ (RF.map_distinguished _
    (DerivedCategory.TStructure.t.triangleLEGE_distinguished (b - N) (b - N + 1) rfl E)) i
    (b - N + N - 1) h (by lia)

end Bounds

end AlgebraicGeometry

end

/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/PullbackTensor/GradedAlgebra.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.SheavesOnSpaces.PullbackTensor.StalkFormula
public import Preliminaries.SheavesOfModules.PullbackTensor.Bilinear

/-!
# The pullback of a sheaf of graded algebras

Let `f : X ⟶ Y` be a morphism of ringed spaces and `A` a sheaf of `ℤ`-graded algebras on `Y`.

## Main definitions

* `DCAG.RingedSpace.stalkMul`: the multiplication of germs given by a bilinear map of sheaves of
  modules.
* `DCAG.RingedSpace.pullbackGradedAlgebra`: the sheaf of graded algebras `f^* A`.

## Main results

* `DCAG.RingedSpace.pullbackStalk_linearMap_ext`: a linear map on the stalk of `f^* G` is
  determined by its values on the germs of the images of sections of `G`.
* `DCAG.RingedSpace.pullbackGradedAlgebra_mul_pullbackUnit`: `G ⟶ f_* f^* G` is multiplicative.
* `DCAG.RingedSpace.pullbackGradedAlgebra_mul_comm`: if `A` is commutative, then so is `f^* A`.

## References

* [Stacks Project, Tag 0098](https://stacks.math.columbia.edu/tag/0098)
* [Stacks Project, Tag 01CD](https://stacks.math.columbia.edu/tag/01CD)
* [Stacks Project, Tag 0FQW](https://stacks.math.columbia.edu/tag/0FQW)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory TopologicalSpace PresheafOfModules Opposite
open scoped TensorProduct
universe u

namespace DCAG.RingedSpace
open DCAG.SheafOfModules.TensorStalkRingedSpace RingedSpaceModuleAdjunction

section SectionExt

variable {X : RingedSpace.{u, u}}

/-- Two sections of a sheaf of modules with equal germs are equal. -/
lemma section_ext_grpGerm (M : SheafOfModules.{u} (structureRingSheaf X))
    (U : Opens X.carrier) (s t : M.val.obj (op U))
    (h : ∀ (p : X.carrier) (hp : p ∈ U),
      grpGerm X M.val p U hp s = grpGerm X M.val p U hp t) :
    s = t :=
  TopCat.Presheaf.section_ext ((SheafOfModules.toSheaf (structureRingSheaf X)).obj M) U s t h

end SectionExt

section StalkMul

variable {X : RingedSpace.{u, u}} {A B C : SheafOfModules.{u} (structureRingSheaf X)}

/-- The linear map `A_p ⊗ B_p ⟶ C_p` given by a bilinear map of sheaves of modules. -/
noncomputable def stalkBilin (β : SheafOfModules.BilinearMap A B C) (p : X.carrier) :
    grpStalk X A.val p ⊗[ringStalk X p] grpStalk X B.val p →ₗ[ringStalk X p]
      grpStalk X C.val p := by
  let tensorProduct :=
    ((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
      (⟨X.presheaf, X.IsSheaf⟩ : Sheaf (JX X) CommRingCat.{u})).obj A).obj B
  letI := stalkModule X tensorProduct.val p
  exact (stalkMapL X tensorProduct.val C.val (ofBilinearSheaf β).val p).comp
    (tensorStalkEquiv p A B).symm.toLinearMap

/-- The product in `C_p` of elements of `A_p` and `B_p`, for a bilinear map of sheaves of modules.
-/
noncomputable def stalkMul (β : SheafOfModules.BilinearMap A B C) (p : X.carrier)
    (m : grpStalk X A.val p) (n : grpStalk X B.val p) : grpStalk X C.val p :=
  stalkBilin β p (m ⊗ₜ[ringStalk X p] n)

/-- The product of the germs of `x` and `y` is the germ of their product. -/
lemma stalkMul_grpGerm (β : SheafOfModules.BilinearMap A B C) (p : X.carrier)
    (U : Opens X.carrier) (hp : p ∈ U) (x : A.val.obj (op U)) (y : B.val.obj (op U)) :
    stalkMul β p (grpGerm X A.val p U hp x) (grpGerm X B.val p U hp y) =
      grpGerm X C.val p U hp (β.app (op U) x y) := by
  change stalkMapL X _ _ (ofBilinearSheaf β).val p ((tensorStalkEquiv p A B).symm _) = _
  rw [(LinearEquiv.symm_apply_eq _).2 (tensorStalkEquiv_germ p A B U hp x y).symm]
  exact (DCAG.SheafOfModules.TensorStalkRingedSpace.stalkMapL_germ X (ofBilinearSheaf β).val p U hp
    _).trans
    (congrArg _ (ofBilinearSheaf_unit_tmul β (op U) x y))

/-- The product of germs is additive in the first variable. -/
lemma stalkMul_add_left (β : SheafOfModules.BilinearMap A B C) (p : X.carrier)
    (m m' : grpStalk X A.val p) (n : grpStalk X B.val p) :
    stalkMul β p (m + m') n = stalkMul β p m n + stalkMul β p m' n := by
  change stalkBilin β p ((m + m') ⊗ₜ[ringStalk X p] n) =
    stalkBilin β p (m ⊗ₜ[ringStalk X p] n) + stalkBilin β p (m' ⊗ₜ[ringStalk X p] n)
  rw [TensorProduct.add_tmul, map_add]

/-- The product of germs is additive in the second variable. -/
lemma stalkMul_add_right (β : SheafOfModules.BilinearMap A B C) (p : X.carrier)
    (m : grpStalk X A.val p) (n n' : grpStalk X B.val p) :
    stalkMul β p m (n + n') = stalkMul β p m n + stalkMul β p m n' := by
  change stalkBilin β p (m ⊗ₜ[ringStalk X p] (n + n')) =
    stalkBilin β p (m ⊗ₜ[ringStalk X p] n) + stalkBilin β p (m ⊗ₜ[ringStalk X p] n')
  rw [TensorProduct.tmul_add, map_add]

/-- The product of germs is linear in the first variable. -/
lemma stalkMul_smul_left (β : SheafOfModules.BilinearMap A B C) (p : X.carrier)
    (r : ringStalk X p) (m : grpStalk X A.val p) (n : grpStalk X B.val p) :
    stalkMul β p (r • m) n = r • stalkMul β p m n := by
  change stalkBilin β p ((r • m) ⊗ₜ[ringStalk X p] n) = r • stalkBilin β p (m ⊗ₜ[ringStalk X p] n)
  exact (congrArg (stalkBilin β p) (TensorProduct.smul_tmul' r m n).symm).trans
    (map_smul _ _ _)

/-- The product of germs is linear in the second variable. -/
lemma stalkMul_smul_right (β : SheafOfModules.BilinearMap A B C) (p : X.carrier)
    (r : ringStalk X p) (m : grpStalk X A.val p) (n : grpStalk X B.val p) :
    stalkMul β p m (r • n) = r • stalkMul β p m n := by
  change stalkBilin β p (m ⊗ₜ[ringStalk X p] (r • n)) = r • stalkBilin β p (m ⊗ₜ[ringStalk X p] n)
  exact (congrArg (stalkBilin β p) (TensorProduct.tmul_smul r m n)).trans (map_smul _ _ _)

/-- The product with `n` on the right, as a linear map. -/
noncomputable def stalkMulRight (β : SheafOfModules.BilinearMap A B C) (p : X.carrier)
    (n : grpStalk X B.val p) : grpStalk X A.val p →ₗ[ringStalk X p] grpStalk X C.val p where
  toFun m := stalkMul β p m n
  map_add' m m' := stalkMul_add_left β p m m' n
  map_smul' r m := stalkMul_smul_left β p r m n

/-- The product with `m` on the left, as a linear map. -/
noncomputable def stalkMulLeft (β : SheafOfModules.BilinearMap A B C) (p : X.carrier)
    (m : grpStalk X A.val p) : grpStalk X B.val p →ₗ[ringStalk X p] grpStalk X C.val p where
  toFun n := stalkMul β p m n
  map_add' n n' := stalkMul_add_right β p m n n'
  map_smul' r n := stalkMul_smul_right β p r m n

/-- The map `stalkMulRight β p n` sends `m` to the product of `m` and `n`. -/
@[simp] lemma stalkMulRight_apply (β : SheafOfModules.BilinearMap A B C) (p : X.carrier)
    (n : grpStalk X B.val p) (m : grpStalk X A.val p) : stalkMulRight β p n m = stalkMul β p m n :=
  rfl

/-- The map `stalkMulLeft β p m` sends `n` to the product of `m` and `n`. -/
@[simp] lemma stalkMulLeft_apply (β : SheafOfModules.BilinearMap A B C) (p : X.carrier)
    (m : grpStalk X A.val p) (n : grpStalk X B.val p) : stalkMulLeft β p m n = stalkMul β p m n :=
  rfl

end StalkMul

section Transport

variable {X : RingedSpace.{u, u}}

/-- The isomorphism of stalks given by an equality of sheaves of modules. -/
noncomputable def sheafCast {M N : SheafOfModules.{u} (structureRingSheaf X)} (hMN : M = N)
    (p : X.carrier) : grpStalk X M.val p ≃ₗ[ringStalk X p] grpStalk X N.val p :=
  hMN ▸ LinearEquiv.refl (ringStalk X p) (grpStalk X M.val p)

/-- The isomorphism of stalks given by `rfl` is the identity. -/
@[simp] lemma sheafCast_rfl (M : SheafOfModules.{u} (structureRingSheaf X)) (p : X.carrier) :
    sheafCast (rfl : M = M) p = LinearEquiv.refl (ringStalk X p) (grpStalk X M.val p) := rfl

/-- Sections of two equal sheaves of modules with equal germs are equal. -/
theorem heq_of_sheafCast_grpGerm {M N : SheafOfModules.{u} (structureRingSheaf X)} (hMN : M = N)
    (U : Opens X.carrier) (s : M.val.obj (op U)) (t : N.val.obj (op U))
    (h : ∀ (p : X.carrier) (hp : p ∈ U),
      sheafCast hMN p (grpGerm X M.val p U hp s) = grpGerm X N.val p U hp t) :
    HEq s t := by
  subst hMN
  exact heq_of_eq (section_ext_grpGerm M U s t h)

end Transport

section Generation

variable {X Y : RingedSpace.{u, u}} (f : X ⟶ Y)

/-- Two linear maps on the stalk of `f^* G` that agree on the germs of the images of sections of `G`
are equal. -/
theorem pullbackStalk_linearMap_ext (G : SheafOfModules.{u} (structureRingSheaf Y))
    (p : X.carrier) {P : Type u} [AddCommGroup P] [Module (ringStalk X p) P]
    (l r : grpStalk X ((pullbackFunctor f).obj G).val p →ₗ[ringStalk X p] P)
    (h : ∀ (V : Opens Y.carrier) (hx : f.hom.base p ∈ V) (s : G.val.obj (op V)),
      l (grpGerm X ((pullbackFunctor f).obj G).val p ((opensMap f).obj V) hx
          (pullbackUnit f G (op V) s)) =
        r (grpGerm X ((pullbackFunctor f).obj G).val p ((opensMap f).obj V) hx
          (pullbackUnit f G (op V) s))) :
    l = r := by
  let _ : Algebra (ringStalk Y (f.hom.base p)) (ringStalk X p) :=
    (f.hom.stalkMap p).hom.toAlgebra
  refine linearMap_ext_of_baseChange_generators (pullbackStalkEquiv f G p) l r fun m ↦ ?_
  obtain ⟨V, hx, s, hs⟩ := DCAG.SheafOfModules.exists_grpGerm_eq Y G.val (f.hom.base p) m
  rw [(LinearEquiv.symm_apply_eq _).2
    ((pullbackStalkEquiv_germ f G p V hx s).trans (congrArg _ hs)).symm]
  exact h V hx s

/-- Two linear maps from the stalk of `f^* G` to the stalks of equal sheaves are equal if they agree
on the germs of the images of sections of `G`. -/
private theorem sheafCast_apply_eq_of_pullbackUnit (G : SheafOfModules.{u} (structureRingSheaf Y))
    (p : X.carrier) {M N : SheafOfModules.{u} (structureRingSheaf X)} (e : M = N)
    (μ : grpStalk X ((pullbackFunctor f).obj G).val p →ₗ[ringStalk X p] grpStalk X M.val p)
    (ν : grpStalk X ((pullbackFunctor f).obj G).val p →ₗ[ringStalk X p] grpStalk X N.val p)
    (h : ∀ (V : Opens Y.carrier) (hx : f.hom.base p ∈ V) (s : G.val.obj (op V)),
      sheafCast e p (μ (grpGerm X ((pullbackFunctor f).obj G).val p ((opensMap f).obj V) hx
          (pullbackUnit f G (op V) s))) =
        ν (grpGerm X ((pullbackFunctor f).obj G).val p ((opensMap f).obj V) hx
          (pullbackUnit f G (op V) s)))
    (g : grpStalk X ((pullbackFunctor f).obj G).val p) :
    sheafCast e p (μ g) = ν g :=
  LinearMap.congr_fun (pullbackStalk_linearMap_ext f G p ((sheafCast e p).toLinearMap.comp μ) ν h) g

end Generation

section PullbackAlgebra

variable {X Y : RingedSpace.{u, u}} (f : X ⟶ Y)

/-- The image in `f^* M` of a global section of `M`. -/
noncomputable def pullbackUnitTop (M : SheafOfModules.{u} (structureRingSheaf Y))
    (t : M.sections) : ((pullbackFunctor f).obj M).val.obj (op (⊤ : Opens X.carrier)) :=
  pullbackUnit f M (op ⊤) (t.eval (op ⊤))

/-- The global section of `f^* M` given by a global section of `M`, as a family of sections. -/
noncomputable def pullbackSectionsUnit (M : SheafOfModules.{u} (structureRingSheaf Y))
    (t : M.sections) : ((pullbackFunctor f).obj M).val.sections :=
  ((pullbackFunctor f).obj M).val.sectionsMk
    (fun U ↦ ((pullbackFunctor f).obj M).val.map
      (homOfLE (le_top : U.unop ≤ (⊤ : Opens X.carrier))).op (pullbackUnitTop f M t))
    (fun {U _V} g ↦
      (PresheafOfModules.map_comp_apply ((pullbackFunctor f).obj M).val
          (homOfLE (le_top : U.unop ≤ (⊤ : Opens X.carrier))).op g
          (pullbackUnitTop f M t)).symm.trans
        (PresheafOfModules.congr_map_apply ((pullbackFunctor f).obj M).val
          (Subsingleton.elim _ _) (pullbackUnitTop f M t)))

/-- The value of `pullbackSectionsUnit` over `f⁻¹(V)` is the image of the value over `V`. -/
lemma pullbackSectionsUnit_eval (M : SheafOfModules.{u} (structureRingSheaf Y))
    (t : M.sections) (V : Opens Y.carrier) :
    (pullbackSectionsUnit f M t).eval (op ((opensMap f).obj V)) =
      pullbackUnit f M (op V) (t.eval (op V)) := by
  refine (PresheafOfModules.congr_map_apply ((pullbackFunctor f).obj M).val
    (Subsingleton.elim (homOfLE (le_top : (opensMap f).obj V ≤ (⊤ : Opens X.carrier))).op
      ((opensMap f).op.map (homOfLE (le_top : V ≤ ⊤)).op)) (pullbackUnitTop f M t)).trans ?_
  exact (pullbackUnit_restrict f M (homOfLE (le_top : V ≤ ⊤)).op (t.eval (op ⊤))).trans
    (congrArg _ (PresheafOfModules.sections_property t (homOfLE (le_top : V ≤ ⊤)).op))

/-- The germ of the image in `f^* M` of a section does not change under restriction of the section.
-/
lemma grpGerm_pullbackUnit_restrict (M : SheafOfModules.{u} (structureRingSheaf Y))
    (p : X.carrier) {V W : Opens Y.carrier} (hWV : W ≤ V) (hx : f.hom.base p ∈ W)
    (a : M.val.obj (op V)) :
    grpGerm X ((pullbackFunctor f).obj M).val p ((opensMap f).obj W) hx
        (pullbackUnit f M (op W) (M.val.map (homOfLE hWV).op a)) =
      grpGerm X ((pullbackFunctor f).obj M).val p ((opensMap f).obj V) (hWV hx)
        (pullbackUnit f M (op V) a) := by
  have h1 : pullbackUnit f M (op W) (M.val.map (homOfLE hWV).op a) =
      ((pullbackFunctor f).obj M).val.map ((opensMap f).map (homOfLE hWV)).op
        (pullbackUnit f M (op V) a) :=
    (pullbackUnit_restrict f M (homOfLE hWV).op a).symm
  rw [h1]
  exact TopCat.Presheaf.germ_res_apply ((pullbackFunctor f).obj M).val.presheaf
    ((opensMap f).map (homOfLE hWV)) p hx (pullbackUnit f M (op V) a)

/-- The germ of the value of `pullbackSectionsUnit` over `U` is that of `pullbackUnitTop`. -/
private lemma grpGerm_pullbackSectionsUnit (M : SheafOfModules.{u} (structureRingSheaf Y))
    (t : M.sections) (p : X.carrier) (U : Opens X.carrier) (hp : p ∈ U) :
    grpGerm X ((pullbackFunctor f).obj M).val p U hp
        ((pullbackSectionsUnit f M t).eval (op U)) =
      grpGerm X ((pullbackFunctor f).obj M).val p ⊤ (Set.mem_univ p)
        (pullbackUnitTop f M t) :=
  TopCat.Presheaf.germ_res_apply ((pullbackFunctor f).obj M).val.presheaf
    (homOfLE (le_top : U ≤ ⊤)) p hp (pullbackUnitTop f M t)

/-- The germ of `pullbackUnitTop` is that of the image of the value of `t` over `V`. -/
private lemma grpGerm_pullbackUnitTop (M : SheafOfModules.{u} (structureRingSheaf Y))
    (t : M.sections) (p : X.carrier) (V : Opens Y.carrier) (hx : f.hom.base p ∈ V) :
    grpGerm X ((pullbackFunctor f).obj M).val p ⊤ (Set.mem_univ p) (pullbackUnitTop f M t) =
      grpGerm X ((pullbackFunctor f).obj M).val p ((opensMap f).obj V) hx
        (pullbackUnit f M (op V) (t.eval (op V))) :=
  (grpGerm_pullbackSectionsUnit f M t p ((opensMap f).obj V) hx).symm.trans
    (congrArg _ (pullbackSectionsUnit_eval f M t V))

variable (A : SheafOfModules.GradedAlgebra.{u, u} (structureRingSheaf Y))

/-- The product of the germs of the images in the pullback of `a` and `b` is the germ of the image
of their product. -/
lemma stalkMul_pullbackBilinear_germ {M N P : SheafOfModules.{u} (structureRingSheaf Y)}
    (β : SheafOfModules.BilinearMap M N P) (p : X.carrier) (V : Opens Y.carrier)
    (hx : f.hom.base p ∈ V) (a : M.val.obj (op V)) (b : N.val.obj (op V)) :
    stalkMul (pullbackBilinear f β) p
        (grpGerm X ((pullbackFunctor f).obj M).val p ((opensMap f).obj V) hx
          (pullbackUnit f M (op V) a))
        (grpGerm X ((pullbackFunctor f).obj N).val p ((opensMap f).obj V) hx
          (pullbackUnit f N (op V) b)) =
      grpGerm X ((pullbackFunctor f).obj P).val p ((opensMap f).obj V) hx
        (pullbackUnit f P (op V) (β.app (op V) a b)) :=
  (stalkMul_grpGerm (pullbackBilinear f β) p ((opensMap f).obj V) hx _ _).trans
    (congrArg _ (pullbackBilinear_pullbackUnit f β (op V) a b))

/-- Equal sections of equal sheaves of modules on `Y` have equal germs in the pullbacks. -/
lemma sheafCast_germ_pullbackUnit {M N : SheafOfModules.{u} (structureRingSheaf Y)}
    (hMN : M = N) (p : X.carrier) (V : Opens Y.carrier) (hx : f.hom.base p ∈ V)
    (a : M.val.obj (op V)) (b : N.val.obj (op V)) (hab : HEq a b) :
    sheafCast (congrArg (pullbackFunctor f).obj hMN) p
        (grpGerm X ((pullbackFunctor f).obj M).val p ((opensMap f).obj V) hx
          (pullbackUnit f M (op V) a)) =
      grpGerm X ((pullbackFunctor f).obj N).val p ((opensMap f).obj V) hx
        (pullbackUnit f N (op V) b) := by
  subst hMN
  obtain rfl := eq_of_heq hab
  rfl

/-- The multiplication of `f^* A` is associative on the germs of the images in `f^* A` of sections
over one open subset. -/
private lemma assoc_stalk_common (i j k : ℤ) (p : X.carrier) (V : Opens Y.carrier)
    (hx : f.hom.base p ∈ V) (a : (A.piece i).val.obj (op V)) (b : (A.piece j).val.obj (op V))
    (c : (A.piece k).val.obj (op V)) :
    sheafCast (congrArg (fun n ↦ (pullbackFunctor f).obj (A.piece n)) (add_assoc i j k)) p
        (stalkMul (pullbackBilinear f (A.mul (i + j) k)) p
          (stalkMul (pullbackBilinear f (A.mul i j)) p
            (grpGerm X ((pullbackFunctor f).obj (A.piece i)).val p ((opensMap f).obj V) hx
              (pullbackUnit f (A.piece i) (op V) a))
            (grpGerm X ((pullbackFunctor f).obj (A.piece j)).val p ((opensMap f).obj V) hx
              (pullbackUnit f (A.piece j) (op V) b)))
          (grpGerm X ((pullbackFunctor f).obj (A.piece k)).val p ((opensMap f).obj V) hx
            (pullbackUnit f (A.piece k) (op V) c))) =
      stalkMul (pullbackBilinear f (A.mul i (j + k))) p
        (grpGerm X ((pullbackFunctor f).obj (A.piece i)).val p ((opensMap f).obj V) hx
          (pullbackUnit f (A.piece i) (op V) a))
        (stalkMul (pullbackBilinear f (A.mul j k)) p
          (grpGerm X ((pullbackFunctor f).obj (A.piece j)).val p ((opensMap f).obj V) hx
            (pullbackUnit f (A.piece j) (op V) b))
          (grpGerm X ((pullbackFunctor f).obj (A.piece k)).val p ((opensMap f).obj V) hx
            (pullbackUnit f (A.piece k) (op V) c))) := by
  rw [stalkMul_pullbackBilinear_germ, stalkMul_pullbackBilinear_germ,
    stalkMul_pullbackBilinear_germ, stalkMul_pullbackBilinear_germ]
  exact sheafCast_germ_pullbackUnit f (congrArg A.piece (add_assoc i j k)) p V hx _ _
    (A.mul_assoc i j k (op V) a b c)

/-- The multiplication of `f^* A` is associative on the germs of the images in `f^* A` of sections
over three open subsets. -/
private lemma assoc_stalk_gen (i j k : ℤ) (p : X.carrier)
    (Va Vb Vc : Opens Y.carrier) (ha : f.hom.base p ∈ Va) (hb : f.hom.base p ∈ Vb)
    (hc : f.hom.base p ∈ Vc) (a : (A.piece i).val.obj (op Va))
    (b : (A.piece j).val.obj (op Vb)) (c : (A.piece k).val.obj (op Vc)) :
    sheafCast (congrArg (fun n ↦ (pullbackFunctor f).obj (A.piece n)) (add_assoc i j k)) p
        (stalkMul (pullbackBilinear f (A.mul (i + j) k)) p
          (stalkMul (pullbackBilinear f (A.mul i j)) p
            (grpGerm X ((pullbackFunctor f).obj (A.piece i)).val p ((opensMap f).obj Va) ha
              (pullbackUnit f (A.piece i) (op Va) a))
            (grpGerm X ((pullbackFunctor f).obj (A.piece j)).val p ((opensMap f).obj Vb) hb
              (pullbackUnit f (A.piece j) (op Vb) b)))
          (grpGerm X ((pullbackFunctor f).obj (A.piece k)).val p ((opensMap f).obj Vc) hc
            (pullbackUnit f (A.piece k) (op Vc) c))) =
      stalkMul (pullbackBilinear f (A.mul i (j + k))) p
        (grpGerm X ((pullbackFunctor f).obj (A.piece i)).val p ((opensMap f).obj Va) ha
          (pullbackUnit f (A.piece i) (op Va) a))
        (stalkMul (pullbackBilinear f (A.mul j k)) p
          (grpGerm X ((pullbackFunctor f).obj (A.piece j)).val p ((opensMap f).obj Vb) hb
            (pullbackUnit f (A.piece j) (op Vb) b))
          (grpGerm X ((pullbackFunctor f).obj (A.piece k)).val p ((opensMap f).obj Vc) hc
            (pullbackUnit f (A.piece k) (op Vc) c))) := by
  have hxW : f.hom.base p ∈ Va ⊓ Vb ⊓ Vc := ⟨⟨ha, hb⟩, hc⟩
  rw [← grpGerm_pullbackUnit_restrict f (A.piece i)
      p (le_trans inf_le_left inf_le_left : Va ⊓ Vb ⊓ Vc ≤ Va) hxW a,
    ← grpGerm_pullbackUnit_restrict f (A.piece j)
      p (le_trans inf_le_left inf_le_right : Va ⊓ Vb ⊓ Vc ≤ Vb) hxW b,
    ← grpGerm_pullbackUnit_restrict f (A.piece k)
      p (inf_le_right : Va ⊓ Vb ⊓ Vc ≤ Vc) hxW c]
  exact assoc_stalk_common f A i j k p (Va ⊓ Vb ⊓ Vc) hxW _ _ _

/-- The multiplication of `f^* A` is associative on stalks if the first two elements are germs of
the images in `f^* A` of sections. -/
private lemma assoc_stalk_z (i j k : ℤ) (p : X.carrier)
    (Va Vb : Opens Y.carrier) (ha : f.hom.base p ∈ Va) (hb : f.hom.base p ∈ Vb)
    (a : (A.piece i).val.obj (op Va)) (b : (A.piece j).val.obj (op Vb))
    (gz : grpStalk X ((pullbackFunctor f).obj (A.piece k)).val p) :
    sheafCast (congrArg (fun n ↦ (pullbackFunctor f).obj (A.piece n)) (add_assoc i j k)) p
        (stalkMul (pullbackBilinear f (A.mul (i + j) k)) p
          (stalkMul (pullbackBilinear f (A.mul i j)) p
            (grpGerm X ((pullbackFunctor f).obj (A.piece i)).val p ((opensMap f).obj Va) ha
              (pullbackUnit f (A.piece i) (op Va) a))
            (grpGerm X ((pullbackFunctor f).obj (A.piece j)).val p ((opensMap f).obj Vb) hb
              (pullbackUnit f (A.piece j) (op Vb) b))) gz) =
      stalkMul (pullbackBilinear f (A.mul i (j + k))) p
        (grpGerm X ((pullbackFunctor f).obj (A.piece i)).val p ((opensMap f).obj Va) ha
          (pullbackUnit f (A.piece i) (op Va) a))
        (stalkMul (pullbackBilinear f (A.mul j k)) p
          (grpGerm X ((pullbackFunctor f).obj (A.piece j)).val p ((opensMap f).obj Vb) hb
            (pullbackUnit f (A.piece j) (op Vb) b)) gz) := by
  set gx := grpGerm X ((pullbackFunctor f).obj (A.piece i)).val p ((opensMap f).obj Va) ha
    (pullbackUnit f (A.piece i) (op Va) a) with hgx
  set gy := grpGerm X ((pullbackFunctor f).obj (A.piece j)).val p ((opensMap f).obj Vb) hb
    (pullbackUnit f (A.piece j) (op Vb) b) with hgy
  exact sheafCast_apply_eq_of_pullbackUnit f (A.piece k) p _
    (stalkMulLeft (pullbackBilinear f (A.mul (i + j) k)) p
      (stalkMul (pullbackBilinear f (A.mul i j)) p gx gy))
    ((stalkMulLeft (pullbackBilinear f (A.mul i (j + k))) p gx).comp
      (stalkMulLeft (pullbackBilinear f (A.mul j k)) p gy))
    (fun Vc hc c ↦ by
      rw [hgx, hgy]
      exact assoc_stalk_gen f A i j k p Va Vb Vc ha hb hc a b c) gz

/-- The multiplication of `f^* A` is associative on stalks if the first element is the germ of the
image of a section. -/
private lemma assoc_stalk_y (i j k : ℤ) (p : X.carrier)
    (Va : Opens Y.carrier) (ha : f.hom.base p ∈ Va) (a : (A.piece i).val.obj (op Va))
    (gy : grpStalk X ((pullbackFunctor f).obj (A.piece j)).val p)
    (gz : grpStalk X ((pullbackFunctor f).obj (A.piece k)).val p) :
    sheafCast (congrArg (fun n ↦ (pullbackFunctor f).obj (A.piece n)) (add_assoc i j k)) p
        (stalkMul (pullbackBilinear f (A.mul (i + j) k)) p
          (stalkMul (pullbackBilinear f (A.mul i j)) p
            (grpGerm X ((pullbackFunctor f).obj (A.piece i)).val p ((opensMap f).obj Va) ha
              (pullbackUnit f (A.piece i) (op Va) a)) gy) gz) =
      stalkMul (pullbackBilinear f (A.mul i (j + k))) p
        (grpGerm X ((pullbackFunctor f).obj (A.piece i)).val p ((opensMap f).obj Va) ha
          (pullbackUnit f (A.piece i) (op Va) a))
        (stalkMul (pullbackBilinear f (A.mul j k)) p gy gz) := by
  set gx := grpGerm X ((pullbackFunctor f).obj (A.piece i)).val p ((opensMap f).obj Va) ha
    (pullbackUnit f (A.piece i) (op Va) a) with hgx
  exact sheafCast_apply_eq_of_pullbackUnit f (A.piece j) p _
    ((stalkMulRight (pullbackBilinear f (A.mul (i + j) k)) p gz).comp
      (stalkMulLeft (pullbackBilinear f (A.mul i j)) p gx))
    ((stalkMulLeft (pullbackBilinear f (A.mul i (j + k))) p gx).comp
      (stalkMulRight (pullbackBilinear f (A.mul j k)) p gz))
    (fun Vb hb b ↦ by
      rw [hgx]
      exact assoc_stalk_z f A i j k p Va Vb ha hb a b gz) gy

/-- The multiplication of `f^* A` is associative on stalks. -/
private lemma assoc_stalk (i j k : ℤ) (p : X.carrier)
    (gx : grpStalk X ((pullbackFunctor f).obj (A.piece i)).val p)
    (gy : grpStalk X ((pullbackFunctor f).obj (A.piece j)).val p)
    (gz : grpStalk X ((pullbackFunctor f).obj (A.piece k)).val p) :
    sheafCast (congrArg (fun n ↦ (pullbackFunctor f).obj (A.piece n)) (add_assoc i j k)) p
        (stalkMul (pullbackBilinear f (A.mul (i + j) k)) p
          (stalkMul (pullbackBilinear f (A.mul i j)) p gx gy) gz) =
      stalkMul (pullbackBilinear f (A.mul i (j + k))) p gx
        (stalkMul (pullbackBilinear f (A.mul j k)) p gy
          gz) :=
  sheafCast_apply_eq_of_pullbackUnit f (A.piece i) p _
    ((stalkMulRight (pullbackBilinear f (A.mul (i + j) k)) p gz).comp
      (stalkMulRight (pullbackBilinear f (A.mul i j)) p gy))
    (stalkMulRight (pullbackBilinear f (A.mul i (j + k))) p
      (stalkMul (pullbackBilinear f (A.mul j k)) p gy gz))
    (fun Va ha a ↦ assoc_stalk_y f A i j k p Va ha a gy gz) gx

/-- The multiplication of `f^* A` is associative. -/
theorem pullbackMul_assoc (i j k : ℤ) (U : Opens X.carrier)
    (x : ((pullbackFunctor f).obj (A.piece i)).val.obj (op U))
    (y : ((pullbackFunctor f).obj (A.piece j)).val.obj (op U))
    (z : ((pullbackFunctor f).obj (A.piece k)).val.obj (op U)) :
    HEq ((pullbackBilinear f (A.mul (i + j) k)).app (op U)
          ((pullbackBilinear f (A.mul i j)).app (op U) x y) z)
      ((pullbackBilinear f (A.mul i (j + k))).app (op U) x
        ((pullbackBilinear f (A.mul j k)).app (op U) y z)) := by
  refine heq_of_sheafCast_grpGerm
    (congrArg (fun n ↦ (pullbackFunctor f).obj (A.piece n)) (add_assoc i j k)) U _ _
    fun p hp ↦ ?_
  rw [← stalkMul_grpGerm (pullbackBilinear f (A.mul (i + j) k)) p U hp _ z,
    ← stalkMul_grpGerm (pullbackBilinear f (A.mul i j)) p U hp x y,
    ← stalkMul_grpGerm (pullbackBilinear f (A.mul i (j + k))) p U hp x _,
    ← stalkMul_grpGerm (pullbackBilinear f (A.mul j k)) p U hp y z]
  exact assoc_stalk f A i j k p _ _ _

/-- The unit of `f^* A` is a left unit on stalks. -/
private lemma one_mul_stalk (i : ℤ) (p : X.carrier)
    (gx : grpStalk X ((pullbackFunctor f).obj (A.piece i)).val p) :
    sheafCast (congrArg (fun n ↦ (pullbackFunctor f).obj (A.piece n)) (zero_add i)) p
        (stalkMul (pullbackBilinear f (A.mul 0 i)) p
          (grpGerm X ((pullbackFunctor f).obj (A.piece 0)).val p ⊤ (Set.mem_univ p)
            (pullbackUnitTop f (A.piece 0) A.one)) gx) = gx :=
  sheafCast_apply_eq_of_pullbackUnit f (A.piece i) p _
    (stalkMulLeft (pullbackBilinear f (A.mul 0 i)) p
      (grpGerm X ((pullbackFunctor f).obj (A.piece 0)).val p ⊤ (Set.mem_univ p)
        (pullbackUnitTop f (A.piece 0) A.one)))
    LinearMap.id
    (fun V hx a ↦ by
      rw [stalkMulLeft_apply, LinearMap.id_apply,
        grpGerm_pullbackUnitTop f (A.piece 0) A.one p V hx, stalkMul_pullbackBilinear_germ]
      exact sheafCast_germ_pullbackUnit f (congrArg A.piece (zero_add i)) p V hx _ _
        (A.one_mul i (op V) a)) gx

/-- The unit of `f^* A` is a right unit on stalks. -/
private lemma mul_one_stalk (i : ℤ) (p : X.carrier)
    (gx : grpStalk X ((pullbackFunctor f).obj (A.piece i)).val p) :
    sheafCast (congrArg (fun n ↦ (pullbackFunctor f).obj (A.piece n)) (add_zero i)) p
        (stalkMul (pullbackBilinear f (A.mul i 0)) p gx
          (grpGerm X ((pullbackFunctor f).obj (A.piece 0)).val p ⊤ (Set.mem_univ p)
            (pullbackUnitTop f (A.piece 0) A.one))) = gx :=
  sheafCast_apply_eq_of_pullbackUnit f (A.piece i) p _
    (stalkMulRight (pullbackBilinear f (A.mul i 0)) p
      (grpGerm X ((pullbackFunctor f).obj (A.piece 0)).val p ⊤ (Set.mem_univ p)
        (pullbackUnitTop f (A.piece 0) A.one)))
    LinearMap.id
    (fun V hx a ↦ by
      rw [stalkMulRight_apply, LinearMap.id_apply,
        grpGerm_pullbackUnitTop f (A.piece 0) A.one p V hx, stalkMul_pullbackBilinear_germ]
      exact sheafCast_germ_pullbackUnit f (congrArg A.piece (add_zero i)) p V hx _ _
        (A.mul_one i (op V) a)) gx

/-- The unit of `f^* A` is a left unit. -/
theorem pullbackMul_one_mul (i : ℤ) (U : Opens X.carrier)
    (x : ((pullbackFunctor f).obj (A.piece i)).val.obj (op U)) :
    HEq ((pullbackBilinear f (A.mul 0 i)).app (op U)
        ((pullbackSectionsUnit f (A.piece 0) A.one).eval (op U)) x) x := by
  refine heq_of_sheafCast_grpGerm
    (congrArg (fun n ↦ (pullbackFunctor f).obj (A.piece n)) (zero_add i)) U _ _ fun p hp ↦ ?_
  rw [← stalkMul_grpGerm (pullbackBilinear f (A.mul 0 i)) p U hp _ x,
    grpGerm_pullbackSectionsUnit f (A.piece 0) A.one p U hp]
  exact one_mul_stalk f A i p _

/-- The unit of `f^* A` is a right unit. -/
theorem pullbackMul_mul_one (i : ℤ) (U : Opens X.carrier)
    (x : ((pullbackFunctor f).obj (A.piece i)).val.obj (op U)) :
    HEq ((pullbackBilinear f (A.mul i 0)).app (op U) x
        ((pullbackSectionsUnit f (A.piece 0) A.one).eval (op U))) x := by
  refine heq_of_sheafCast_grpGerm
    (congrArg (fun n ↦ (pullbackFunctor f).obj (A.piece n)) (add_zero i)) U _ _ fun p hp ↦ ?_
  rw [← stalkMul_grpGerm (pullbackBilinear f (A.mul i 0)) p U hp x _,
    grpGerm_pullbackSectionsUnit f (A.piece 0) A.one p U hp]
  exact mul_one_stalk f A i p _

/-- If `A` is commutative, then so is the multiplication of the germs of the images in `f^* A` of
sections over one open subset. -/
private lemma comm_stalk_common
    (hc : ∀ (i j : ℤ) (W : (Opens Y.carrier)ᵒᵖ) (a : (A.piece i).val.obj W)
      (b : (A.piece j).val.obj W), HEq ((A.mul i j).app W a b) ((A.mul j i).app W b a))
    (i j : ℤ) (p : X.carrier) (V : Opens Y.carrier) (hx : f.hom.base p ∈ V)
    (a : (A.piece i).val.obj (op V)) (b : (A.piece j).val.obj (op V)) :
    sheafCast (congrArg (fun n ↦ (pullbackFunctor f).obj (A.piece n)) (add_comm i j)) p
        (stalkMul (pullbackBilinear f (A.mul i j)) p
          (grpGerm X ((pullbackFunctor f).obj (A.piece i)).val p ((opensMap f).obj V) hx
            (pullbackUnit f (A.piece i) (op V) a))
          (grpGerm X ((pullbackFunctor f).obj (A.piece j)).val p ((opensMap f).obj V) hx
            (pullbackUnit f (A.piece j) (op V) b))) =
      stalkMul (pullbackBilinear f (A.mul j i)) p
        (grpGerm X ((pullbackFunctor f).obj (A.piece j)).val p ((opensMap f).obj V) hx
          (pullbackUnit f (A.piece j) (op V) b))
        (grpGerm X ((pullbackFunctor f).obj (A.piece i)).val p ((opensMap f).obj V) hx
          (pullbackUnit f (A.piece i) (op V) a)) := by
  rw [stalkMul_pullbackBilinear_germ, stalkMul_pullbackBilinear_germ]
  exact sheafCast_germ_pullbackUnit f (congrArg A.piece (add_comm i j)) p V hx _ _
    (hc i j (op V) a b)

/-- If `A` is commutative, then so is the multiplication of the germs of the images in `f^* A` of
sections over two open subsets. -/
private lemma comm_stalk_gen
    (hc : ∀ (i j : ℤ) (W : (Opens Y.carrier)ᵒᵖ) (a : (A.piece i).val.obj W)
      (b : (A.piece j).val.obj W), HEq ((A.mul i j).app W a b) ((A.mul j i).app W b a))
    (i j : ℤ) (p : X.carrier) (Va Vb : Opens Y.carrier) (ha : f.hom.base p ∈ Va)
    (hb : f.hom.base p ∈ Vb) (a : (A.piece i).val.obj (op Va))
    (b : (A.piece j).val.obj (op Vb)) :
    sheafCast (congrArg (fun n ↦ (pullbackFunctor f).obj (A.piece n)) (add_comm i j)) p
        (stalkMul (pullbackBilinear f (A.mul i j)) p
          (grpGerm X ((pullbackFunctor f).obj (A.piece i)).val p ((opensMap f).obj Va) ha
            (pullbackUnit f (A.piece i) (op Va) a))
          (grpGerm X ((pullbackFunctor f).obj (A.piece j)).val p ((opensMap f).obj Vb) hb
            (pullbackUnit f (A.piece j) (op Vb) b))) =
      stalkMul (pullbackBilinear f (A.mul j i)) p
        (grpGerm X ((pullbackFunctor f).obj (A.piece j)).val p ((opensMap f).obj Vb) hb
          (pullbackUnit f (A.piece j) (op Vb) b))
        (grpGerm X ((pullbackFunctor f).obj (A.piece i)).val p ((opensMap f).obj Va) ha
          (pullbackUnit f (A.piece i) (op Va) a)) := by
  have hxW : f.hom.base p ∈ Va ⊓ Vb := ⟨ha, hb⟩
  rw [← grpGerm_pullbackUnit_restrict f (A.piece i) p (inf_le_left : Va ⊓ Vb ≤ Va) hxW a,
    ← grpGerm_pullbackUnit_restrict f (A.piece j) p (inf_le_right : Va ⊓ Vb ≤ Vb) hxW b]
  exact comm_stalk_common f A hc i j p (Va ⊓ Vb) hxW _ _

/-- If `A` is commutative, then the germ of the image in `f^* A` of a section commutes with every
element of the stalk. -/
private lemma comm_stalk_y
    (hc : ∀ (i j : ℤ) (W : (Opens Y.carrier)ᵒᵖ) (a : (A.piece i).val.obj W)
      (b : (A.piece j).val.obj W), HEq ((A.mul i j).app W a b) ((A.mul j i).app W b a))
    (i j : ℤ) (p : X.carrier) (Va : Opens Y.carrier) (ha : f.hom.base p ∈ Va)
    (a : (A.piece i).val.obj (op Va))
    (gy : grpStalk X ((pullbackFunctor f).obj (A.piece j)).val p) :
    sheafCast (congrArg (fun n ↦ (pullbackFunctor f).obj (A.piece n)) (add_comm i j)) p
        (stalkMul (pullbackBilinear f (A.mul i j)) p
          (grpGerm X ((pullbackFunctor f).obj (A.piece i)).val p ((opensMap f).obj Va) ha
            (pullbackUnit f (A.piece i) (op Va) a)) gy) =
      stalkMul (pullbackBilinear f (A.mul j i)) p gy
        (grpGerm X ((pullbackFunctor f).obj (A.piece i)).val p ((opensMap f).obj Va) ha
          (pullbackUnit f (A.piece i) (op Va) a)) := by
  set gx := grpGerm X ((pullbackFunctor f).obj (A.piece i)).val p ((opensMap f).obj Va) ha
    (pullbackUnit f (A.piece i) (op Va) a) with hgx
  exact sheafCast_apply_eq_of_pullbackUnit f (A.piece j) p _
    (stalkMulLeft (pullbackBilinear f (A.mul i j)) p gx)
    (stalkMulRight (pullbackBilinear f (A.mul j i)) p gx)
    (fun Vb hb b ↦ by
      rw [hgx]
      exact comm_stalk_gen f A hc i j p Va Vb ha hb a b) gy

/-- If `A` is commutative, then so is the multiplication of `f^* A` on stalks. -/
private lemma comm_stalk
    (hc : ∀ (i j : ℤ) (W : (Opens Y.carrier)ᵒᵖ) (a : (A.piece i).val.obj W)
      (b : (A.piece j).val.obj W), HEq ((A.mul i j).app W a b) ((A.mul j i).app W b a))
    (i j : ℤ) (p : X.carrier)
    (gx : grpStalk X ((pullbackFunctor f).obj (A.piece i)).val p)
    (gy : grpStalk X ((pullbackFunctor f).obj (A.piece j)).val p) :
    sheafCast (congrArg (fun n ↦ (pullbackFunctor f).obj (A.piece n)) (add_comm i j)) p
        (stalkMul (pullbackBilinear f (A.mul i j)) p gx gy) =
      stalkMul (pullbackBilinear f (A.mul j i)) p gy gx :=
  sheafCast_apply_eq_of_pullbackUnit f (A.piece i) p _
    (stalkMulRight (pullbackBilinear f (A.mul i j)) p gy)
    (stalkMulLeft (pullbackBilinear f (A.mul j i)) p gy)
    (fun Va ha a ↦ comm_stalk_y f A hc i j p Va ha a gy) gx

/-- If `A` is commutative, then so is the multiplication of `f^* A`. -/
theorem pullbackMul_mul_comm
    (hc : ∀ (i j : ℤ) (W : (Opens Y.carrier)ᵒᵖ) (a : (A.piece i).val.obj W)
      (b : (A.piece j).val.obj W), HEq ((A.mul i j).app W a b) ((A.mul j i).app W b a))
    (i j : ℤ) (U : Opens X.carrier)
    (x : ((pullbackFunctor f).obj (A.piece i)).val.obj (op U))
    (y : ((pullbackFunctor f).obj (A.piece j)).val.obj (op U)) :
    HEq ((pullbackBilinear f (A.mul i j)).app (op U) x y)
      ((pullbackBilinear f (A.mul j i)).app (op U) y x) := by
  refine heq_of_sheafCast_grpGerm
    (congrArg (fun n ↦ (pullbackFunctor f).obj (A.piece n)) (add_comm i j)) U _ _ fun p hp ↦ ?_
  rw [← stalkMul_grpGerm (pullbackBilinear f (A.mul i j)) p U hp x y,
    ← stalkMul_grpGerm (pullbackBilinear f (A.mul j i)) p U hp y x]
  exact comm_stalk f A hc i j p _ _

/-- The pullback of a sheaf of graded algebras: its pieces are the pullbacks of the pieces. -/
noncomputable def pullbackGradedAlgebra :
    SheafOfModules.GradedAlgebra.{u, u} (structureRingSheaf X) where
  piece n := (pullbackFunctor f).obj (A.piece n)
  mul i j := pullbackBilinear f (A.mul i j)
  one := pullbackSectionsUnit f (A.piece 0) A.one
  mul_assoc i j k U x y z := by
    obtain ⟨U⟩ := U
    exact pullbackMul_assoc f A i j k U x y z
  one_mul i U x := by
    obtain ⟨U⟩ := U
    exact pullbackMul_one_mul f A i U x
  mul_one i U x := by
    obtain ⟨U⟩ := U
    exact pullbackMul_mul_one f A i U x

/-- The piece of degree `n` of `f^* A` is the pullback of that of `A`. -/
@[simp] lemma pullbackGradedAlgebra_piece (n : ℤ) :
    (pullbackGradedAlgebra f A).piece n = (pullbackFunctor f).obj (A.piece n) := rfl

/-- The multiplication of `f^* A` is the pullback of that of `A`. -/
@[simp] lemma pullbackGradedAlgebra_mul (i j : ℤ) :
    (pullbackGradedAlgebra f A).mul i j = pullbackBilinear f (A.mul i j) := rfl

/-- The product in `f^* A` of the images of `a` and `b` is the image of their product. -/
lemma pullbackGradedAlgebra_mul_pullbackUnit (i j : ℤ) (V : Opens Y.carrier)
    (a : (A.piece i).val.obj (op V)) (b : (A.piece j).val.obj (op V)) :
    ((pullbackGradedAlgebra f A).mul i j).app (op ((opensMap f).obj V))
        (pullbackUnit f (A.piece i) (op V) a) (pullbackUnit f (A.piece j) (op V) b) =
      pullbackUnit f (A.piece (i + j)) (op V) ((A.mul i j).app (op V) a b) :=
  pullbackBilinear_pullbackUnit f (A.mul i j) (op V) a b

/-- The unit of `f^* A` is the image of the unit of `A`. -/
lemma pullbackGradedAlgebra_one_eval (V : Opens Y.carrier) :
    (pullbackGradedAlgebra f A).one.eval (op ((opensMap f).obj V)) =
      pullbackUnit f (A.piece 0) (op V) (A.one.eval (op V)) :=
  pullbackSectionsUnit_eval f (A.piece 0) A.one V

/-- If `A` is commutative, then so is `f^* A`. -/
theorem pullbackGradedAlgebra_mul_comm
    (hc : ∀ (i j : ℤ) (W : (Opens Y.carrier)ᵒᵖ) (a : (A.piece i).val.obj W)
      (b : (A.piece j).val.obj W), HEq ((A.mul i j).app W a b) ((A.mul j i).app W b a))
    (i j : ℤ) (W : (Opens X.carrier)ᵒᵖ)
    (x : ((pullbackGradedAlgebra f A).piece i).val.obj W)
    (y : ((pullbackGradedAlgebra f A).piece j).val.obj W) :
    HEq (((pullbackGradedAlgebra f A).mul i j).app W x y)
      (((pullbackGradedAlgebra f A).mul j i).app W y x) := by
  obtain ⟨U⟩ := W
  exact pullbackMul_mul_comm f A hc i j U x y

end PullbackAlgebra

end DCAG.RingedSpace

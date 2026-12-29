/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Monoidal/DualityFormulaYoneda.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.Adjunction.Basic
public import Mathlib.CategoryTheory.Equivalence
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
public import Mathlib.CategoryTheory.Opposites

/-!
# The Yoneda argument for the duality formula `a(M) ≅ R𝓗om(Lf^* D(M), a(K))`

Let `𝒳`, `𝒴` be categories with tensor bifunctors `T`, internal hom bifunctors `H` and
tensor–hom bijections `(A ⟶ H(B, Z)) ≃ (T(A, B) ⟶ Z)` natural in `A` and `B`. Let
`π : 𝒳 ⥤ 𝒴` and `p : 𝒴 ⥤ 𝒳`, let `a` be right adjoint to `π` between full subcategories
`P_𝒳`, `P_𝒴`, let `ρ : T(πF, D) ⟶ π T(F, pD)` be a projection formula map, invertible on
`P_𝒳 × P_𝒴`, and let `β : M ⟶ H(H(M, K), K)` be a natural biduality morphism. On a class `𝓜` of
objects on which `β` is invertible and the relevant objects lie in `P_𝒳`, `P_𝒴`, the chain of
bijections of [Stacks, Tag 0AU2]

`Hom(F, H(pD(M), aK)) = Hom(T(F, pD(M)), aK) = Hom(π T(F, pD(M)), K) = Hom(T(πF, D(M)), K)`
`= Hom(πF, D(D(M))) = Hom(πF, M) = Hom(F, aM)`

is natural in `F ∈ P_𝒳` and in `M ∈ 𝓜`, so Yoneda's lemma gives a natural isomorphism
`a(M) ≅ H(p D(M), a(K))`.

## References

* [Stacks Project, Tag 0AU2](https://stacks.math.columbia.edu/tag/0AU2)
-/

@[expose] public noncomputable section

open CategoryTheory Opposite

namespace CategoryTheory.DualityFormula

/-! ### An adjunction between full subcategories read through equivalences -/

section Transport

variable {𝒳 𝒴 𝒳' 𝒴' : Type*} [Category 𝒳] [Category 𝒴] [Category 𝒳'] [Category 𝒴']
  (EX : 𝒳 ≌ 𝒳') (EY : 𝒴 ≌ 𝒴') (π : 𝒳 ⥤ 𝒴) (π' : 𝒳' ⥤ 𝒴')
  (eπ : π ⋙ EY.functor ≅ EX.functor ⋙ π') (PX' : ObjectProperty 𝒳') (PY' : ObjectProperty 𝒴')
  (πQ : PX'.FullSubcategory ⥤ PY'.FullSubcategory) (eQ : πQ ⋙ PY'.ι ≅ PX'.ι ⋙ π')
  (a' : PY'.FullSubcategory ⥤ PX'.FullSubcategory) (adj : πQ ⊣ a')

/-- The property of objects of `𝒴` whose image under `EY` has property `PY'`. -/
abbrev transportedProperty : ObjectProperty 𝒴 := fun M => PY' (EY.functor.obj M)

end Transport

end CategoryTheory.DualityFormula

end

module

public import BCHM.Types.Graphs
import BCHM.Session4.ExFloorRounding
import BCHM.Session4.PreservedRay
import BCHM.Session4.DirShiftBase
import BCHM.Session4.NonLocus
import BCHM.Session4.DirRepresentative
import BCHM.Session2.ResolutionStalk
import BCHM.Types.Quotient
import BCHM.Session5.Ample

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Session4

variable {k : Type u} [Field k] {X Y : Variety k}

/-- The prime-floor flip applies to a rational lowering which keeps the
chosen floor component. Rank-one numerical comparison transfers the
relative ampleness to the original adjoint on the same model. -/
theorem flipAlongFloorOfPrime [IsAlgClosed k] {p : ℕ} [CharP k p] (hp : p.Prime)
    (a : Modification X Y) (ha : Contraction a.f)
    (hs : Small a) (hrank : RankOne a.f) (hf : QFactorial X)
    (K B : Divisor X) (h : Dlt K B) (hb : IsBoundary B)
    (S : Prime X) (hS : B S = 1) (hSneg : Ample a.f (-S.divisor))
    (hNeg : Ample a.f (-(K+B)))
    (flip : ∀ H, Graphs.NegativeFloor a K S H → FlipExists a K (S.divisor+H)) : FlipExists a K B := by
  have hx := h.1.2.1.1
  obtain ⟨G, hGe, hGB, hGq, hGS, hGlt, hGneg⟩ :=
    roundBoundaryOffFloor a.projective hx hf K B hb S hS hNeg
  have hDG : Dlt K G := Directed.dlt_lower h (realCartierOfFactorial hf _) hGe hGB
  have hGu (P : Prime X) : G P = 1 ↔ P = S := by
    refine ⟨fun hp => ?_, fun he => he.symm ▸ hGS⟩
    by_contra hne
    exact ((hGlt P hne).ne hp).elim
  have hZero := Directed.dlt_unique hp hDG hGu
  have hplt : Plt K G := by
    refine ⟨hDG.1, fun T hT t E hExc d hd => ?_⟩
    obtain ⟨d', hd', hnon⟩ := hDG.1.2.2 T hT t E
    have he := Session4.discrepancyUnique hDG.1.2.1 hT hd hd'
    refine lt_of_le_of_ne (he.symm ▸ hnon) fun hz => ?_
    have hcenter := hZero T hT t E (hz.symm ▸ hd)
    exact hExc (hcenter.symm ▸ S.property)
  let H := G-S.divisor
  have hHfix : S.divisor+H = G := by dsimp [H]; abel
  have hH₀ : H S = 0 := by simp [H, Prime.divisor, hGS]
  have hHq (Q : Prime X) (hQ : Q ≠ S) : H Q = G Q := by
    simp [H, Prime.divisor, Ne.symm hQ]
  have hHrat : RationalDiv H := by
    intro Q
    by_cases hQ : Q = S
    · subst Q
      exact ⟨0, by simp [hH₀]⟩
    · rw [hHq Q hQ]
      exact hGq Q
  have hHlt (Q : Prime X) : H Q < 1 := by
    by_cases hQ : Q = S
    · subst Q
      rw [hH₀]
      exact zero_lt_one
    · rw [hHq Q hQ]
      exact hGlt Q hQ
  have hFloor : Graphs.NegativeFloor a K S H :=
    ⟨hf, by rwa [hHfix], hHrat, hH₀, hHlt, hs, ha, hrank, hSneg,
      by rw [add_assoc, hHfix]; exact hGneg⟩
  have hflip := flip H hFloor
  rw [hHfix] at hflip
  obtain ⟨φ, b, J, hbf, hbs, hbc, hy, hJ, hJa⟩ := hflip
  have hsmall : SmallMap φ := by
    intro E hE
    apply Resolution.coheight_one b ha.2.1
    have hEq : b.f (φ.b.f E.val) = a.f (φ.a.f E.val) := by
      rw [hbf]
      exact congrArg (fun f : φ.W.S ⟶ Y.S => f E.val) φ.overBase.symm
    rw [hEq]
    exact hs ⟨_, hE⟩
  have hnJ : Nef φ.ρ J := by rw [← hbf]; exact Session5.nefOfAmple hJa
  obtain ⟨L, hL, _⟩ := transformUnique hx φ (K+B)
  exact ⟨φ, b, L, hbf, hbs, hbc, hy, hL, by
    rw [hbf]
    exact preservedRay a.projective hx hf hrank φ hsmall hy hGneg hNeg hJ hL hnJ⟩

end BCHM.Session4
end

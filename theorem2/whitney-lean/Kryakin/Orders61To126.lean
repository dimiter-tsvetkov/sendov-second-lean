import WhitneyLean
import Kryakin.Packed

open scoped ENNReal Interval
open Polynomial Set MeasureTheory
noncomputable section
namespace Whitney.Kryakin

variable {n : ℕ} {f : ℝ → ℝ}

/- The rational bound of Lemma 9 with the two comparison products. -/
set_option maxHeartbeats 24000000

theorem packed_order_61 : fastPair 61 < 93/100 := by decide +kernel
theorem packed_order_62 : fastPair 62 < 93/100 := by decide +kernel
theorem packed_order_63 : fastPair 63 < 93/100 := by decide +kernel
theorem packed_order_64 : fastPair 64 < 93/100 := by decide +kernel
theorem packed_order_65 : fastPair 65 < 93/100 := by decide +kernel
theorem packed_order_66 : fastPair 66 < 93/100 := by decide +kernel
theorem packed_order_67 : fastPair 67 < 93/100 := by decide +kernel
theorem packed_order_68 : fastPair 68 < 93/100 := by decide +kernel
theorem packed_order_69 : fastPair 69 < 93/100 := by decide +kernel
theorem packed_order_70 : fastPair 70 < 93/100 := by decide +kernel
theorem packed_order_71 : fastPair 71 < 93/100 := by decide +kernel
theorem packed_order_72 : fastPair 72 < 93/100 := by decide +kernel
theorem packed_order_73 : fastPair 73 < 93/100 := by decide +kernel
theorem packed_order_74 : fastPair 74 < 93/100 := by decide +kernel
theorem packed_order_75 : fastPair 75 < 93/100 := by decide +kernel
theorem packed_order_76 : fastPair 76 < 93/100 := by decide +kernel
theorem packed_order_77 : fastPair 77 < 93/100 := by decide +kernel
theorem packed_order_78 : fastPair 78 < 93/100 := by decide +kernel
theorem packed_order_79 : fastPair 79 < 93/100 := by decide +kernel
theorem packed_order_80 : fastPair 80 < 93/100 := by decide +kernel
theorem packed_order_81 : fastPair 81 < 93/100 := by decide +kernel
theorem packed_order_82 : fastPair 82 < 93/100 := by decide +kernel
theorem packed_order_83 : fastPair 83 < 93/100 := by decide +kernel
theorem packed_order_84 : fastPair 84 < 93/100 := by decide +kernel
theorem packed_order_85 : fastPair 85 < 93/100 := by decide +kernel
theorem packed_order_86 : fastPair 86 < 93/100 := by decide +kernel
theorem packed_order_87 : fastPair 87 < 93/100 := by decide +kernel
theorem packed_order_88 : fastPair 88 < 93/100 := by decide +kernel
theorem packed_order_89 : fastPair 89 < 93/100 := by decide +kernel
theorem packed_order_90 : fastPair 90 < 93/100 := by decide +kernel
theorem packed_order_91 : fastPair 91 < 93/100 := by decide +kernel
theorem packed_order_92 : fastPair 92 < 93/100 := by decide +kernel
theorem packed_order_93 : fastPair 93 < 93/100 := by decide +kernel
theorem packed_order_94 : fastPair 94 < 93/100 := by decide +kernel
theorem packed_order_95 : fastPair 95 < 93/100 := by decide +kernel
theorem packed_order_96 : fastPair 96 < 93/100 := by decide +kernel
theorem packed_order_97 : fastPair 97 < 93/100 := by decide +kernel
theorem packed_order_98 : fastPair 98 < 93/100 := by decide +kernel
theorem packed_order_99 : fastPair 99 < 93/100 := by decide +kernel
theorem packed_order_100 : fastPair 100 < 93/100 := by decide +kernel
theorem packed_order_101 : fastPair 101 < 93/100 := by decide +kernel
theorem packed_order_102 : fastPair 102 < 93/100 := by decide +kernel
theorem packed_order_103 : fastPair 103 < 93/100 := by decide +kernel
theorem packed_order_104 : fastPair 104 < 93/100 := by decide +kernel
theorem packed_order_105 : fastPair 105 < 93/100 := by decide +kernel
theorem packed_order_106 : fastPair 106 < 93/100 := by decide +kernel
theorem packed_order_107 : fastPair 107 < 93/100 := by decide +kernel
theorem packed_order_108 : fastPair 108 < 93/100 := by decide +kernel
theorem packed_order_109 : fastPair 109 < 93/100 := by decide +kernel
theorem packed_order_110 : fastPair 110 < 93/100 := by decide +kernel
theorem packed_order_111 : fastPair 111 < 93/100 := by decide +kernel
theorem packed_order_112 : fastPair 112 < 93/100 := by decide +kernel
theorem packed_order_113 : fastPair 113 < 93/100 := by decide +kernel
theorem packed_order_114 : fastPair 114 < 93/100 := by decide +kernel
theorem packed_order_115 : fastPair 115 < 93/100 := by decide +kernel
theorem packed_order_116 : fastPair 116 < 93/100 := by decide +kernel
theorem packed_order_117 : fastPair 117 < 93/100 := by decide +kernel
theorem packed_order_118 : fastPair 118 < 93/100 := by decide +kernel
theorem packed_order_119 : fastPair 119 < 93/100 := by decide +kernel
theorem packed_order_120 : fastPair 120 < 93/100 := by decide +kernel
theorem packed_order_121 : fastPair 121 < 93/100 := by decide +kernel
theorem packed_order_122 : fastPair 122 < 93/100 := by decide +kernel
theorem packed_order_123 : fastPair 123 < 93/100 := by decide +kernel
theorem packed_order_124 : fastPair 124 < 93/100 := by decide +kernel
theorem packed_order_125 : fastPair 125 < 93/100 := by decide +kernel
theorem packed_order_126 : fastPair 126 < 93/100 := by decide +kernel

theorem packed_range_61_126 (hl : 61 ≤ n) (hu : n ≤ 126) : fastPair n < 93/100 := by
  interval_cases n
  · exact packed_order_61
  · exact packed_order_62
  · exact packed_order_63
  · exact packed_order_64
  · exact packed_order_65
  · exact packed_order_66
  · exact packed_order_67
  · exact packed_order_68
  · exact packed_order_69
  · exact packed_order_70
  · exact packed_order_71
  · exact packed_order_72
  · exact packed_order_73
  · exact packed_order_74
  · exact packed_order_75
  · exact packed_order_76
  · exact packed_order_77
  · exact packed_order_78
  · exact packed_order_79
  · exact packed_order_80
  · exact packed_order_81
  · exact packed_order_82
  · exact packed_order_83
  · exact packed_order_84
  · exact packed_order_85
  · exact packed_order_86
  · exact packed_order_87
  · exact packed_order_88
  · exact packed_order_89
  · exact packed_order_90
  · exact packed_order_91
  · exact packed_order_92
  · exact packed_order_93
  · exact packed_order_94
  · exact packed_order_95
  · exact packed_order_96
  · exact packed_order_97
  · exact packed_order_98
  · exact packed_order_99
  · exact packed_order_100
  · exact packed_order_101
  · exact packed_order_102
  · exact packed_order_103
  · exact packed_order_104
  · exact packed_order_105
  · exact packed_order_106
  · exact packed_order_107
  · exact packed_order_108
  · exact packed_order_109
  · exact packed_order_110
  · exact packed_order_111
  · exact packed_order_112
  · exact packed_order_113
  · exact packed_order_114
  · exact packed_order_115
  · exact packed_order_116
  · exact packed_order_117
  · exact packed_order_118
  · exact packed_order_119
  · exact packed_order_120
  · exact packed_order_121
  · exact packed_order_122
  · exact packed_order_123
  · exact packed_order_124
  · exact packed_order_125
  · exact packed_order_126

end Whitney.Kryakin

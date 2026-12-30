module

public import PeakReview.Proofs.MixM4.Part0098

/-! Mixed root 4, leaves 1944235 through 1963459 of the proposed subdivision.
The unsigned trace checks both children even if an earlier guard could have closed their parent. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Fast.M4

set_option maxHeartbeats 40000000
set_option maxRecDepth 32768

theorem part_lrrrlllrrrlrllrrlllr : start.l.r.r.r.l.l.l.r.r.r.l.r.l.l.r.r.l.l.l.r.ok := by
  apply Work.checked _ 0x6ccd9ce1b360d9b1b361b36366c0d99b1b36367381b36366c35b1b36036e337186cd8d9b0d9b1b3606ae6e1b1ce38366c6cd86cd8d9b00d6cd8e1b36366c36c706ccd9b86cd836c6b61b636c06d36366c3719b361ad835a6d1b4d873a370db0e71b1b600d9b1b3741b36361cf0d86cd8d9b0d9b1acd83786e06ccd9366c6c366b1b51ac39c6c738c6cd8d9b06cd8d9b0d6c06e3636364d9ce1b361ae360e669ce39c0d5b326cb4d9ce1ad381b5368d369b51b3600dad16b365728c738e60
  decide +kernel

theorem part_lrrrlllrrrlrllrrlll : start.l.r.r.r.l.l.l.r.r.r.l.r.l.l.r.r.l.l.l.ok :=
  Work.join start.l.r.r.r.l.l.l.r.r.r.l.r.l.l.r.r.l.l.l (by decide +kernel) part_lrrrlllrrrlrllrrllll part_lrrrlllrrrlrllrrlllr

theorem part_lrrrlllrrrlrllrrllr : start.l.r.r.r.l.l.l.r.r.r.l.r.l.l.r.r.l.l.r.ok := by
  apply Work.checked _ 0x6cd8d6366c6cd8366c366c6cd86cd8d9b070d9b1b36366c1b36366c3706cd8d8d9b1b360d9b03666cd8e1b361b36366c6cd8366c1ad9b1c366c6d86c3666cd8d9b06d8d6c360366c6cd86cd866b6366c39b0b1b36366c366c6c38d9b1b361b36366c1c1b36364d9b1b360e366c6c9b36366c1ce035c9b0d9b1b361b36366c1c6cd8d9b0db1ad831b36366c366c6cd8366c366c6cd86cd8d9b0706cd8d8d9b1b360e366c6cd86cd8d9b070d9c6cd8d9b06cd86cd8d8d9b1b360d9b01b4db0dc2ce71b16366c6cd86cd8d9b071b36366c369b60b835b1b361cd859b4db0dc2c6cd8d9b0d9b1b360e366c6cd86cd8d9b0701ad360
  decide +kernel

theorem part_lrrrlllrrrlrllrrll : start.l.r.r.r.l.l.l.r.r.r.l.r.l.l.r.r.l.l.ok :=
  Work.join start.l.r.r.r.l.l.l.r.r.r.l.r.l.l.r.r.l.l (by decide +kernel) part_lrrrlllrrrlrllrrlll part_lrrrlllrrrlrllrrllr

theorem part_lrrrlllrrrlrllrrlrll : start.l.r.r.r.l.l.l.r.r.r.l.r.l.l.r.r.l.r.l.l.ok := by
  apply Work.checked _ 0x1b36366c366c6cd8366c366c6cd86cd8d9b06cd83669b33661b36366c361acd8d9b1b360d9b1b361b0366c6cd86cd8d9b06cd86cd8d9b0d9b1b360d9b06ad99b30d9b1b361b36366c0d669b36366c1b36366c360366c6cd86cd8d9b066cd8d9b0d69b360c6cd8d9b0d9b1b360d9c366c6cd86cd8d9b061b36366c366c6cd834d9b1b361b36366c18d9b1b361b36366c1b361b36366c366c6cd8366c035c9ad0
  decide +kernel

theorem part_lrrrlllrrrlrllrrlrlr : start.l.r.r.r.l.l.l.r.r.r.l.r.l.l.r.r.l.r.l.r.ok := by
  apply Work.checked _ 0x1b3366366c6cd8366c6cd86c366c6cd86cd8d9b06d9b0d835b33586cd8d9b0d9b1b3606b4d99b30d9b1b361b366c036669b370d9b06cd8d9b0db3606e36366366c6cd8366c6cd86c1b666cc366c6cd86cd8d9b0356cd37186cd8d9b0d9b1b3600d9b1b361b36366c1a6cd8d9b0d9b1b360c6cd8d9b0d9b1b360d9b0d9b1b361b36366c1b3606cd8d9b0d9b1b360d9b0d9b1b361b36366c1b0d9a6cc6cd8d9b06cd8d9b0d86cd8d9b0d9b1b360da6c0396d49ad0
  decide +kernel

theorem part_lrrrlllrrrlrllrrlrl : start.l.r.r.r.l.l.l.r.r.r.l.r.l.l.r.r.l.r.l.ok :=
  Work.join start.l.r.r.r.l.l.l.r.r.r.l.r.l.l.r.r.l.r.l (by decide +kernel) part_lrrrlllrrrlrllrrlrll part_lrrrlllrrrlrllrrlrlr

theorem part_lrrrlllrrrlrllrrlrr : start.l.r.r.r.l.l.l.r.r.r.l.r.l.l.r.r.l.r.r.ok := by
  apply Work.checked _ 0x6cd8d9b0d9b1b360e366c6cd86b6366c18d9b1b361b36366c1b361b36366c366c6cd838366c6cd86cd8d9b071b36366c366c6cd8386cd8d9b0d9b1b360d9b0d9b1b361b36366c1b360369b61b859ce362c6cd8d9b0d9b1b360cd9b1b361b66c186b6366c39b0b8da6d86e16366c6cd86cd8d9b071b36366c366c6cd830369b0d6c6b61b6c19ce362c6cd8d9b0d9b1b360cd9b1b361b36366c186cd8d9b0d6c6cd83369b61b858d9b1b361b36366c1c6cd8d9b0d9b1b360e06ce2b95369ad86e167368d8a39c6c59b38b1b36366c366cd8336c6b61ce1606ce0
  decide +kernel

theorem part_lrrrlllrrrlrllrrlr : start.l.r.r.r.l.l.l.r.r.r.l.r.l.l.r.r.l.r.ok :=
  Work.join start.l.r.r.r.l.l.l.r.r.r.l.r.l.l.r.r.l.r (by decide +kernel) part_lrrrlllrrrlrllrrlrl part_lrrrlllrrrlrllrrlrr

theorem part_lrrrlllrrrlrllrrl : start.l.r.r.r.l.l.l.r.r.r.l.r.l.l.r.r.l.ok :=
  Work.join start.l.r.r.r.l.l.l.r.r.r.l.r.l.l.r.r.l (by decide +kernel) part_lrrrlllrrrlrllrrll part_lrrrlllrrrlrllrrlr

theorem part_lrrrlllrrrlrllrrrlll : start.l.r.r.r.l.l.l.r.r.r.l.r.l.l.r.r.r.l.l.l.ok := by
  apply Work.checked _ 0x6cd8d9b0d9b1b360d9b1b361b2d9b0366c6b1b36367381b36366c366c6cd80d69b1b36366c1b3636366c6cd81b36366c6cd8366c6cd8d9b00d6cd8d61b636c366d06ccd9b1b360d9b46e06cd8d9b0d9b1c6ce38366c6cd86cd8e366c701b36366c36699b30d99b361b3633598366c6cd86b4da366c1b36366c3671c6cda00d9cab51ab4dc715ca872da90
  decide +kernel

theorem part_lrrrlllrrrlrllrrrllr : start.l.r.r.r.l.l.l.r.r.r.l.r.l.l.r.r.r.l.l.r.ok := by
  apply Work.checked _ 0x6cd8d8d9b1b360d9b1b346cd8d9b0366c738e70d9b06b4d8d9ce1b8d80d9c6cd8d9b06cd8d9b1b3606b66c6c3666cd8d9b00d9b1b361b3638d9b1c1b3366c366c71b36381b36366c35a6b46b4da0d9b1b361ad35a35a6b406cd8d9b0d9b1b360d9b1b361ad3366c0d9b636c1ce39c1b4d8d9b06cd8d9ce835a6c6cd80355a9ce362b6651b2ad536c6b61ce15cda36286d68b5cad460
  decide +kernel

theorem part_lrrrlllrrrlrllrrrll : start.l.r.r.r.l.l.l.r.r.r.l.r.l.l.r.r.r.l.l.ok :=
  Work.join start.l.r.r.r.l.l.l.r.r.r.l.r.l.l.r.r.r.l.l (by decide +kernel) part_lrrrlllrrrlrllrrrlll part_lrrrlllrrrlrllrrrllr

theorem part_lrrrlllrrrlrllrrrlr : start.l.r.r.r.l.l.l.r.r.r.l.r.l.l.r.r.r.l.r.ok := by
  apply Work.checked _ 0x1b363635b360d9b1b361ad0d9b1b36366c1b34d8d9b1b3603671b36361b36366c6cd81ccd9b0e66cd8d80d6ce1ce37073366c6c39c6c1d98da6d1cd835b361cd8e701e6366c35b386cd8366c6cd873366c1b36366c3667300dad16ce56a272da43b1b361b66366c1b36358d9b1b360d9b1b361cb41b363635b360d9b1b361ad0d9c6cd8d9b06b36366c6cd8073366c6c366c3671b36366c1b360db361b636c369b6073366c6c366d1b035b38738d8733666c371b0798d9b1ce0d6cd8738e7006cb6b139720
  decide +kernel

theorem part_lrrrlllrrrlrllrrrl : start.l.r.r.r.l.l.l.r.r.r.l.r.l.l.r.r.r.l.ok :=
  Work.join start.l.r.r.r.l.l.l.r.r.r.l.r.l.l.r.r.r.l (by decide +kernel) part_lrrrlllrrrlrllrrrll part_lrrrlllrrrlrllrrrlr

theorem part_lrrrlllrrrlrllrrrrll : start.l.r.r.r.l.l.l.r.r.r.l.r.l.l.r.r.r.r.l.l.ok := by
  apply Work.checked _ 0x6cd8d9b0d99b30d99b361b333660d9b1b361b36366c1b36366c366c6cd80d9b1b361b36366c1b36366c3666cd81b36358d9b1b360d9b1b361b36366c0359b3636686cd8d9b0db3606ccd8d9b1b360d6c6cd86c1d9a366c6cd86cd9b036b361b366c366b01ad9b1b30db1ad86d8db03669b36366c1b4db0d9b40eb46cd8d9b0d6c6b606d99b30db1b61b36c00dac5ae5689cb690
  decide +kernel

theorem part_lrrrlllrrrlrllrrrrlr : start.l.r.r.r.l.l.l.r.r.r.l.r.l.l.r.r.r.r.l.r.ok := by
  apply Work.checked _ 0x6cd8d9b0d9b1b360d9b1b361b3366c0d9b1b361b36367381b36366c366c6cd80d9b1b1b36366c1b36366c366c6cd81b3639c7386cd835a6c6ce70d9b00d6ccd986cd8d9b0db1ad81acd366c6e360db1b61b4db01b36366c3666cc366c6cd86ccd6606cd8d9b0d9b1c6cd8e0d666cd86e3638d9b1c0d9b1b361b4d8d69b06cd8d9b0d99c6b4d803569b8e2b65472ad5369b61b85738d8a1b58b5cad10
  decide +kernel

theorem part_lrrrlllrrrlrllrrrrl : start.l.r.r.r.l.l.l.r.r.r.l.r.l.l.r.r.r.r.l.ok :=
  Work.join start.l.r.r.r.l.l.l.r.r.r.l.r.l.l.r.r.r.r.l (by decide +kernel) part_lrrrlllrrrlrllrrrrll part_lrrrlllrrrlrllrrrrlr

theorem part_lrrrlllrrrlrllrrrrr : start.l.r.r.r.l.l.l.r.r.r.l.r.l.l.r.r.r.r.r.ok := by
  apply Work.checked _ 0x6d9c39c6e0e66ccd86e360ec73639c1b670e71b03cc6cd86d9c366c1b36366c366c6cd8366c6cd873366c0366c6c6cd8d9b06cd86cd8d9b0d9b1b360d9b06ccd9b1b360d9b1b361b66c0d66c6cd8d9b06b635b0d81ccd9b1b0db1b61b0d9c6cd8d9b06cd836cd361b635b0db1b606b366c6b0db1b61b3680396d26b90d6b361b368d86ccd9b1ac366c1d98da6d1b360d6ccd873639c06d9c39c6c366b361b8d83a738dc1b66371b01b36366c366c6cd838d6c6cd86d8d6c18d9b1b1b36366c1b5b0d86cd8d9b0d9b1b360d9b0366c6c6cd8d9b06cd86cd8d9b0d6c6cd8386ccd9b1b30d6c6cd86c366c6cd8d9b06db0d806b935a0
  decide +kernel

theorem part_lrrrlllrrrlrllrrrr : start.l.r.r.r.l.l.l.r.r.r.l.r.l.l.r.r.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.r.r.r.l.r.l.l.r.r.r.r (by decide +kernel) part_lrrrlllrrrlrllrrrrl part_lrrrlllrrrlrllrrrrr

theorem part_lrrrlllrrrlrllrrr : start.l.r.r.r.l.l.l.r.r.r.l.r.l.l.r.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.r.r.r.l.r.l.l.r.r.r (by decide +kernel) part_lrrrlllrrrlrllrrrl part_lrrrlllrrrlrllrrrr

theorem part_lrrrlllrrrlrllrr : start.l.r.r.r.l.l.l.r.r.r.l.r.l.l.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.r.r.r.l.r.l.l.r.r (by decide +kernel) part_lrrrlllrrrlrllrrl part_lrrrlllrrrlrllrrr

theorem part_lrrrlllrrrlrllr : start.l.r.r.r.l.l.l.r.r.r.l.r.l.l.r.ok :=
  Work.join start.l.r.r.r.l.l.l.r.r.r.l.r.l.l.r (by decide +kernel) part_lrrrlllrrrlrllrl part_lrrrlllrrrlrllrr

theorem part_lrrrlllrrrlrll : start.l.r.r.r.l.l.l.r.r.r.l.r.l.l.ok :=
  Work.join start.l.r.r.r.l.l.l.r.r.r.l.r.l.l (by decide +kernel) part_lrrrlllrrrlrlll part_lrrrlllrrrlrllr

theorem part_lrrrlllrrrlrlrl : start.l.r.r.r.l.l.l.r.r.r.l.r.l.r.l.ok := by
  apply Work.checked _ 0x1b395a366ce2e6436b1ad682cdac6cd61cda16366572a73639c3371b146e362b6653671b3619cd8e70c1ab4d995ca8e55a9b8d8ad9941a9ccb366c5b388d9b16a6e363366c4359ad1acd9b1682c3569b362d9c46ab5366c66cd886cd68d9b38b4199b39968d69b362d436b1b3582c738dc3371b14d9b386cd873366c30d9ce19b370c798dc6c35b386cd80d995ca9b3639c3371b146e362b6714d9b1b36866cd8dc2c0d94d9b172a738e70e4dc6c61b36336714d9b386ce1cce70c1acd9b16cd88d9b16a738dc3366c41a60e6d1b166e362c6b35a359cb436b1b5a0b4dac6b5a1cda161b58d6b0e6c2d39b46e16359b362e472d39b1b16cd886b3968d672e416c6ce5a3672e436b1ad682d02
  decide +kernel

theorem part_lrrrlllrrrlrlrrl : start.l.r.r.r.l.l.l.r.r.r.l.r.l.r.r.l.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_lrrrlllrrrlrlrrrl : start.l.r.r.r.l.l.l.r.r.r.l.r.l.r.r.r.l.ok := by
  apply Work.checked _ 0x1ad68d9cb439b582d369b587385a3655aa7368d8b371b161b32b654db1ad86d8db067368d8b06b3568db0d5a9b8e2cd95819ab4d995ca8d56a6e362cd99436b1d1ad68e830d66ccb91acd996cc86d68dc85c6cd68d9ad0da6d60b46e362b6714d9b1b361b635b066d8d6c369b60c39c696738d8a6cce36c70cd6c6c6d8db060d56a738d2cdc7161acb365b316c0d3655aa7368d8b371b161b38ad9536c6d86d36c19cda362c1ace568db0d69b32e51b581a0
  decide +kernel

theorem part_lrrrlllrrrlrlrrrrl : start.l.r.r.r.l.l.l.r.r.r.l.r.l.r.r.r.r.l.ok := by
  apply Work.checked _ 0x6cd8b66535cc69b370c36c66b631cd36c68355a9b362b6651b2ad5366c66cd8a0d4d9c5aa6cd8cd9b11b362d9535b1a6cd8c1acd9b16cc8d5a6cd8b66c4198ec6ce1ad98d9874d9b0ec6cd81cd3b1a366c6d9b06cd8d8d606ce366c3366c7386366ccd86cd86ccd6c6cc366c0d6cc6c9ccd9b0c798dc6c35b386cd806e38c6cd9c3670e673863cc6e361ad9c366c0ec6ce1ae63661d366c3b1b36039c6c56e3629b3636c6d83369b1b36861b38e70ce71b14d9acd86cd86ccdb1b0c0d990
  decide +kernel

theorem part_lrrrlllrrrlrlrrrrr : start.l.r.r.r.l.l.l.r.r.r.l.r.l.r.r.r.r.r.ok := by
  apply Work.checked _ 0x72ad539c6c66ce28d995ca9ccdc3371b183569cab546ad4d995ca834d59b362d9c46ccb5366c5b3621b35a359b32d058d9c6d361b31b3639b0c6b66c39c6c3666b6361b3606b670d9c399b361b30f31ce361ad9c366c073639c336714d9b1b361ad8d6c19b635b0da6d830d9b1cd8673639c31b336366c6cd83670d6c6b1b635b0606ca73639c3371b14d9b1b63686cd86cd8d9b430d9c7386738dc31b366c366c399b361b3603655ca9b4da39b0cdc6c51b38ad994db1b61b4db066cda39b0c0e50
  decide +kernel

theorem part_lrrrlllrrrlrlrrrr : start.l.r.r.r.l.l.l.r.r.r.l.r.l.r.r.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.r.r.r.l.r.l.r.r.r.r (by decide +kernel) part_lrrrlllrrrlrlrrrrl part_lrrrlllrrrlrlrrrrr

theorem part_lrrrlllrrrlrlrrr : start.l.r.r.r.l.l.l.r.r.r.l.r.l.r.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.r.r.r.l.r.l.r.r.r (by decide +kernel) part_lrrrlllrrrlrlrrrl part_lrrrlllrrrlrlrrrr

theorem part_lrrrlllrrrlrlrr : start.l.r.r.r.l.l.l.r.r.r.l.r.l.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.r.r.r.l.r.l.r.r (by decide +kernel) part_lrrrlllrrrlrlrrl part_lrrrlllrrrlrlrrr

theorem part_lrrrlllrrrlrlr : start.l.r.r.r.l.l.l.r.r.r.l.r.l.r.ok :=
  Work.join start.l.r.r.r.l.l.l.r.r.r.l.r.l.r (by decide +kernel) part_lrrrlllrrrlrlrl part_lrrrlllrrrlrlrr

theorem part_lrrrlllrrrlrl : start.l.r.r.r.l.l.l.r.r.r.l.r.l.ok :=
  Work.join start.l.r.r.r.l.l.l.r.r.r.l.r.l (by decide +kernel) part_lrrrlllrrrlrll part_lrrrlllrrrlrlr

theorem part_lrrrlllrrrlrrlll : start.l.r.r.r.l.l.l.r.r.r.l.r.r.l.l.l.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_lrrrlllrrrlrrllrl : start.l.r.r.r.l.l.l.r.r.r.l.r.r.l.l.r.l.ok := by
  apply Work.checked _ 0x1ad68d66b435b22e5b26b44d69ad1ccb536717286cd8d69ad05b3635a6b4369ad608d5a72ad472ad4db1c56cca1b62d6b1c19b4b5ac70e5b226d8d8b67136c6e1a6e36235a6cd86cd6866cd68db0c6ccd98d9b360d9c366cd8736183569b38b51cab54e6c6e16e3883a4d5a732d46d8d8b9539b1b866ce21ad35a3569aad0720
  decide +kernel

theorem part_lrrrlllrrrlrrllrrll : start.l.r.r.r.l.l.l.r.r.r.l.r.r.l.l.r.r.l.l.ok := by
  apply Work.checked _ 0x1b359b0d9ad86d8366c6b3587368d839b6386d8d9c0d6ccd61b4db0d9b41b34d99b30e6c6e0735b1b60ec6d8e035a6cd1b35a1b386cd68db0c6cd9b0da70d9a7361cc1b34d98d9b1b360d9b0d9b1b361ad366c1b360db361b366c36c1b3666cc366b1b00d726b4366c6cd86ce1b3636c391b636c6c366c6ce06ccd99ac36d1b0d9b1b35a1b360ec6cda36c1ae6c36c6c06d8d8cd9c4db1b8726ce30da6cd86cda19b368db0c6cd8d9b30d9b0d9b1b61b3806b4da0
  decide +kernel

theorem part_lrrrlllrrrlrrllrrlr : start.l.r.r.r.l.l.l.r.r.r.l.r.r.l.l.r.r.l.r.ok := by
  apply Work.checked _ 0x1b368e6c339c6c63669ad1ad8d9b06cd86d8d68d9b60d9c0da6b46d36c19b368e70c6cd8d9b1b360db46c359b1ad8d9b06cd80d9c572a6cd6c39b0ce6c6c61cd8dc33665366c6cd86b635b066d8db0d9b430394d956a9b368dc3371b186e3633654da6c6d368673639c306ad3956a8e55a9cd8dc33665068
  decide +kernel

theorem part_lrrrlllrrrlrrllrrl : start.l.r.r.r.l.l.l.r.r.r.l.r.r.l.l.r.r.l.ok :=
  Work.join start.l.r.r.r.l.l.l.r.r.r.l.r.r.l.l.r.r.l (by decide +kernel) part_lrrrlllrrrlrrllrrll part_lrrrlllrrrlrrllrrlr

theorem part_lrrrlllrrrlrrllrrr : start.l.r.r.r.l.l.l.r.r.r.l.r.r.l.l.r.r.r.ok := by
  apply Work.checked _ 0x1b38b54dc6c66ce239c6e19b3626cd9a39b0d98e6c6e1835a72b472ad4dc6c5b320d359cad1aad371c5cc86cd6359ab418db1b1c9b38c734db1873366b0db1c366c6d8730e731b63981ccb53671728db1b1a6ce26cd8d371b181ad3a1ccb53666a36c6c69b389b6393671835a6b4732d3996a0e90
  decide +kernel

theorem part_lrrrlllrrrlrrllrr : start.l.r.r.r.l.l.l.r.r.r.l.r.r.l.l.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.r.r.r.l.r.r.l.l.r.r (by decide +kernel) part_lrrrlllrrrlrrllrrl part_lrrrlllrrrlrrllrrr

theorem part_lrrrlllrrrlrrllr : start.l.r.r.r.l.l.l.r.r.r.l.r.r.l.l.r.ok :=
  Work.join start.l.r.r.r.l.l.l.r.r.r.l.r.r.l.l.r (by decide +kernel) part_lrrrlllrrrlrrllrl part_lrrrlllrrrlrrllrr

theorem part_lrrrlllrrrlrrll : start.l.r.r.r.l.l.l.r.r.r.l.r.r.l.l.ok :=
  Work.join start.l.r.r.r.l.l.l.r.r.r.l.r.r.l.l (by decide +kernel) part_lrrrlllrrrlrrlll part_lrrrlllrrrlrrllr

theorem part_lrrrlllrrrlrrlrl : start.l.r.r.r.l.l.l.r.r.r.l.r.r.l.r.l.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_lrrrlllrrrlrrlrrlll : start.l.r.r.r.l.l.l.r.r.r.l.r.r.l.r.r.l.l.l.ok := by
  apply Work.checked _ 0x6cd8d9b0d9a6cd83670d9b1b361acd9b06c8d9b3661b6386cd8d9b30d9c0d9b1b31b36366c1b66c361b36366c366c6cd8366c1ad66c366c6cd86cd9b0366ccd986cd9b0d80d9b361ad85b358db09b358db0cd6c6d11b36366c366c6cd83366c6cd86b366c18d9b1b361acd9b06cc6cd8d9b0d9b360e40d727435a6cd86cd6866cd68db0c6cd6366c398d9b31b61c86cd8d9b0d9b1b360d9c366c6cd86b4d9b06366c6cd36686cd68d86ccd98d9a6cd836701b6362e54db1b16ce235a6cd86cd6866cd68d89acd9b0d9ac3366cd1b6181ad30
  decide +kernel

theorem part_lrrrlllrrrlrrlrrllr : start.l.r.r.r.l.l.l.r.r.r.l.r.r.l.r.r.l.l.r.ok := by
  apply Work.checked _ 0x6cd8d9b0dad83371c5366c6cd86b6366c19ad8d9b0d9ad830d9b1b361b36366c19ad8d9b0dad831b36366c366c6cd8366c366c6cd86cd8d9b060e55aa6cd6c362e54738e2b6714d9b1b361b66c19b35b0d8a0d9366572a6cd6c36c339b1b11ce362cd9c5366c6cd86b6366c19ad8d9b0d9ad8306ad355a8e55a9b638ae541c8
  decide +kernel

theorem part_lrrrlllrrrlrrlrrll : start.l.r.r.r.l.l.l.r.r.r.l.r.r.l.r.r.l.l.ok :=
  Work.join start.l.r.r.r.l.l.l.r.r.r.l.r.r.l.r.r.l.l (by decide +kernel) part_lrrrlllrrrlrrlrrlll part_lrrrlllrrrlrrlrrllr

theorem part_lrrrlllrrrlrrlrrlr : start.l.r.r.r.l.l.l.r.r.r.l.r.r.l.r.r.l.r.ok := by
  apply Work.checked _ 0x6ab4dc6c5b3239b46c5ca9b35b0e6c2e6c6e10d69ad1ab4e55a82d69cad1aad371c5aa1b4b59ad04da6c5b389b38b991b3668d6c34d9ac6d84d66d869b6368d0732d4d5a369b16ce26ce2e641d2732d4e65a8db1b16ce26d8d8cd9c435a6b4732d3996a08
  decide +kernel

theorem part_lrrrlllrrrlrrlrrl : start.l.r.r.r.l.l.l.r.r.r.l.r.r.l.r.r.l.ok :=
  Work.join start.l.r.r.r.l.l.l.r.r.r.l.r.r.l.r.r.l (by decide +kernel) part_lrrrlllrrrlrrlrrll part_lrrrlllrrrlrrlrrlr

theorem part_lrrrlllrrrlrrlrrrll : start.l.r.r.r.l.l.l.r.r.r.l.r.r.l.r.r.r.l.l.ok := by
  apply Work.checked _ 0x1d8d6c6c36cd86d8e0d99b31b36366c1b36366c36cd80d9b1b361b3366c1b36366c3666cc1b3366366c6cd8366c6cd86cd8d9b00d6ccd86cd8d9b0d9b3606cd3666cc366cd86c1cdb1b0db1b6381ad99b30d9b1b361b366c0d9a6cd3661b36366c366b603a6cd68db07636c6c0359aad1ab4dc715ca86cb690db346cd6c36c1b3666b0d9b1b606d9c39cc1d9a366d1cd835b3358738dc0d9b1b361b36366c1b36366c35a06ccd8d9b1b360d9b346c3666cc6b6366c1b360db1b6361b66c36c703669b34d986cd8d9b0d86ccd98d9b1b360db361b076366cd86d836cd86cd636c01b2da4d720
  decide +kernel

theorem part_lrrrlllrrrlrrlrrrlrl : start.l.r.r.r.l.l.l.r.r.r.l.r.r.l.r.r.r.l.r.l.ok := by
  apply Work.checked _ 0x1b36366c35b1b360d9b0db1ad86d36c1b30d669b36366c1b636c361b336366c6cd836d1b0366c6cd8d9b06cd86b4d8d6c6b60d9b06b66c6c36c6d86d36c0d99b36366c1b368d80db1ad86d36c19b368dc31b36366c366c6cd8366c366c6cd86cd6c186cd8d9b0db1ad8336c6d86d3686366c6cd86cd8d9b06cd86cd8d9b0d9b1b360d9b00d69b0
  decide +kernel

theorem part_lrrrlllrrrlrrlrrrlrr : start.l.r.r.r.l.l.l.r.r.r.l.r.r.l.r.r.r.l.r.r.ok := by
  apply Work.checked _ 0x6b36366c6cd8369b61b0d9b1ac6cd8d9b06cd835b33586b6366c36c6d81b3366c6cc36c6d86cda035b34d86d36c36c1b3366c6cd0d9b1b07668db1b61b36835b34d86cd8e6c0366c6cd86cd8d9b06cd86cd8d9b0d6c6cd831b36366c366c6cd836cd86c366c6cd86cd8d9b06cd81b36366c366c6cd8366c366c6cd86cd8d9b070d99ac6cd8d9b06cd8d9b0d86cd8d9b0d9b1b360dad86c035c9ad0
  decide +kernel

theorem part_lrrrlllrrrlrrlrrrlr : start.l.r.r.r.l.l.l.r.r.r.l.r.r.l.r.r.r.l.r.ok :=
  Work.join start.l.r.r.r.l.l.l.r.r.r.l.r.r.l.r.r.r.l.r (by decide +kernel) part_lrrrlllrrrlrrlrrrlrl part_lrrrlllrrrlrrlrrrlrr

theorem part_lrrrlllrrrlrrlrrrl : start.l.r.r.r.l.l.l.r.r.r.l.r.r.l.r.r.r.l.ok :=
  Work.join start.l.r.r.r.l.l.l.r.r.r.l.r.r.l.r.r.r.l (by decide +kernel) part_lrrrlllrrrlrrlrrrll part_lrrrlllrrrlrrlrrrlr

theorem part_lrrrlllrrrlrrlrrrrl : start.l.r.r.r.l.l.l.r.r.r.l.r.r.l.r.r.r.r.l.ok := by
  apply Work.checked _ 0x763670db31cc3a6c3b1b6386d9a36706cd36636366c6cd86c0d9b1ad8726cd8db0d1ce4db1a1acd99b30db1b0d9b1b3661b63839b386d8e6035ac6cd686b90d9b361b386cdb0e61b4e61b66366b1b60d9acd86d8d83731cd06d8d8cd9c4db19b38c359b31b35a1b31b358db0e46d8e6366d87206b935a0
  decide +kernel

theorem part_lrrrlllrrrlrrlrrrrr : start.l.r.r.r.l.l.l.r.r.r.l.r.r.l.r.r.r.r.r.ok := by
  apply Work.checked _ 0x6cd8d9b0d69b360d9c35b1b361b35a1b2366c6ccd986cd8d86ccd6369b360db1c0d9b1b361b36366c1b361b36366c366c6cd8366c1b3666cc366c6cd86cd9b0366c6cd8d9a1b4d6c360366d1b619b63626cd9b0e6c39366d1b861b36366c369b360cda6b61b3686366c6cd86cd8d9b06ce1b36366c366cd8366035a70d9b46d866d8d89b366366d0d9c366c6e1c86b6366c369ad8366369b61cda18d99b31b36366c1b68d86cd3668d9b360d9c06ce2d4dc6c5b388d9b46d85b329b366c39b0ce6c6e181b4e0
  decide +kernel

theorem part_lrrrlllrrrlrrlrrrr : start.l.r.r.r.l.l.l.r.r.r.l.r.r.l.r.r.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.r.r.r.l.r.r.l.r.r.r.r (by decide +kernel) part_lrrrlllrrrlrrlrrrrl part_lrrrlllrrrlrrlrrrrr

theorem part_lrrrlllrrrlrrlrrr : start.l.r.r.r.l.l.l.r.r.r.l.r.r.l.r.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.r.r.r.l.r.r.l.r.r.r (by decide +kernel) part_lrrrlllrrrlrrlrrrl part_lrrrlllrrrlrrlrrrr

theorem part_lrrrlllrrrlrrlrr : start.l.r.r.r.l.l.l.r.r.r.l.r.r.l.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.r.r.r.l.r.r.l.r.r (by decide +kernel) part_lrrrlllrrrlrrlrrl part_lrrrlllrrrlrrlrrr

theorem part_lrrrlllrrrlrrlr : start.l.r.r.r.l.l.l.r.r.r.l.r.r.l.r.ok :=
  Work.join start.l.r.r.r.l.l.l.r.r.r.l.r.r.l.r (by decide +kernel) part_lrrrlllrrrlrrlrl part_lrrrlllrrrlrrlrr

theorem part_lrrrlllrrrlrrl : start.l.r.r.r.l.l.l.r.r.r.l.r.r.l.ok :=
  Work.join start.l.r.r.r.l.l.l.r.r.r.l.r.r.l (by decide +kernel) part_lrrrlllrrrlrrll part_lrrrlllrrrlrrlr

theorem part_lrrrlllrrrlrrrl : start.l.r.r.r.l.l.l.r.r.r.l.r.r.r.l.ok := by
  apply Work.checked _ 0x7368d8adc714d9ab46b3956a1cb645b535ad0e70a36b1ad68736859cda370a6ad366572a3956a738d8cd994369c6b5a383359ccb46b36717321b58d6b4160e55a9ce8e2b6546ce2b9536b1ad6873859cda36282
  decide +kernel

theorem part_lrrrlllrrrlrrrrl : start.l.r.r.r.l.l.l.r.r.r.l.r.r.r.r.l.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_lrrrlllrrrlrrrrrl : start.l.r.r.r.l.l.l.r.r.r.l.r.r.r.r.r.l.ok := by
  apply Work.checked _ 0x738d8b36714db16b3956a1cb645cb64d722369b586e16738d8b1ab4d995ca8d56a6e362cd99436b1c6b5a3a0cdb1c6b5a3a1cb6610
  decide +kernel

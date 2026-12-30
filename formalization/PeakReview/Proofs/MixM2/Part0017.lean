module

public import PeakReview.Proofs.MixM2.Part0016

/-! Mixed root 2, leaves 299312 through 316797 of the proposed subdivision.
The unsigned trace checks both children even if an earlier guard could have closed their parent. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Fast.M2

set_option maxHeartbeats 40000000
set_option maxRecDepth 32768

theorem part_lllllrrlrllrllrrr : start.l.l.l.l.l.r.r.l.r.l.l.r.l.l.r.r.r.ok := by
  apply Work.checked _ 0x1b38dcc75a1b9c36b40e66cd635ac0d6cb619b8b8f1e1e3b05d93b43b1e7023a5c9ce71ce0d06ccd98d99733233569ccd8d2ec71b8691b2d936731b181ad353a65a9b3233966b1d3b43b1d82e7a84e71c5b321cb4e5c8db475a1d4ea1738e7080ec6e986d6c1e33a98eb19cc3ad19d66b0c758c0
  decide +kernel

theorem part_lllllrrlrllrllrr : start.l.l.l.l.l.r.r.l.r.l.l.r.l.l.r.r.ok :=
  Work.join start.l.l.l.l.l.r.r.l.r.l.l.r.l.l.r.r (by decide +kernel) part_lllllrrlrllrllrrl part_lllllrrlrllrllrrr

theorem part_lllllrrlrllrllr : start.l.l.l.l.l.r.r.l.r.l.l.r.l.l.r.ok :=
  Work.join start.l.l.l.l.l.r.r.l.r.l.l.r.l.l.r (by decide +kernel) part_lllllrrlrllrllrl part_lllllrrlrllrllrr

theorem part_lllllrrlrllrll : start.l.l.l.l.l.r.r.l.r.l.l.r.l.l.ok :=
  Work.join start.l.l.l.l.l.r.r.l.r.l.l.r.l.l (by decide +kernel) part_lllllrrlrllrlll part_lllllrrlrllrllr

theorem part_lllllrrlrllrlr : start.l.l.l.l.l.r.r.l.r.l.l.r.l.r.ok := by
  apply Work.checked _ 0x1b371c399b338399ae9c36d0763366b46da036673b434733366c1b3336c9d8e9873ad0366c6cc66cd9636700e9b46e63730798ec0d9b1b361b36361b8d98e66cd8366b46cd68366c6cda1b3701b3a34d7468d9b1ce0e66c763667074eb6606b4e9ac39d906b5358d9b01b33663666b4367471b38e706d36366c0ece63635b1b41d99a035ad389b986ab5a4e1d3346cd8d9a9b343366c6d24dad16c8d6cd16cd5272e40d716b709b32e59d11b3369a346ad4d6a365cb49a18
  decide +kernel

theorem part_lllllrrlrllrl : start.l.l.l.l.l.r.r.l.r.l.l.r.l.ok :=
  Work.join start.l.l.l.l.l.r.r.l.r.l.l.r.l (by decide +kernel) part_lllllrrlrllrll part_lllllrrlrllrlr

theorem part_lllllrrlrllrr : start.l.l.l.l.l.r.r.l.r.l.l.r.r.ok := by
  apply Work.checked _ 0x1db0b673613731b39c19ce399cc239b45d89cdb0e9b60d0d9d8e1b39c16e70d9cc26b7236d0d9b1b36836c6c6cd836b1b586ce6366b41b5a368e69b40d1ae6366c36c6cd836366cc73366c1ce36b46d83a71b4d6074c0d99b31b2d986cd39c6a3666e341ab535728d9738d1b38b67181b236e1726cd9b0b73846dc2dc4d9b61b70478d9b0b67361371d35ad06d8da366b41b363c7813b1b361ce6c1738dad1b60da71b4d683738738e9b40c1b363666cc39c74c9b3b191b8d9371b20d69ab51ccd366a366c69ce340d0
  decide +kernel

theorem part_lllllrrlrllr : start.l.l.l.l.l.r.r.l.r.l.l.r.ok :=
  Work.join start.l.l.l.l.l.r.r.l.r.l.l.r (by decide +kernel) part_lllllrrlrllrl part_lllllrrlrllrr

theorem part_lllllrrlrll : start.l.l.l.l.l.r.r.l.r.l.l.ok :=
  Work.join start.l.l.l.l.l.r.r.l.r.l.l (by decide +kernel) part_lllllrrlrlll part_lllllrrlrllr

theorem part_lllllrrlrlr : start.l.l.l.l.l.r.r.l.r.l.r.ok := by
  apply Work.checked _ 0x1ab4e5d1b62e91b2e4e5a0db1b61b1d3689b4db0e6730d9a6ce646cda07435ba3741d86d9725b2f1226ce639c6c399cc6cd86ec8dd8336b5a61bb306365b2076435a5a9ad68c66b4d5a8d31acd68cd69ab51a39836735d0f0f11b339935a798d46b64db19b36361b2d06d3686ee28d69e2ae5421cad5359684
  decide +kernel

theorem part_lllllrrlrl : start.l.l.l.l.l.r.r.l.r.l.ok :=
  Work.join start.l.l.l.l.l.r.r.l.r.l (by decide +kernel) part_lllllrrlrll part_lllllrrlrlr

theorem part_lllllrrlrr : start.l.l.l.l.l.r.r.l.r.r.ok := by
  apply Work.checked _ 0x1b71bc6f187307f0f0f06e78e1e7801ccecc73730dd00
  decide +kernel

theorem part_lllllrrlr : start.l.l.l.l.l.r.r.l.r.ok :=
  Work.join start.l.l.l.l.l.r.r.l.r (by decide +kernel) part_lllllrrlrl part_lllllrrlrr

theorem part_lllllrrl : start.l.l.l.l.l.r.r.l.ok :=
  Work.join start.l.l.l.l.l.r.r.l (by decide +kernel) part_lllllrrll part_lllllrrlr

theorem part_lllllrrrlllll : start.l.l.l.l.l.r.r.r.l.l.l.l.l.ok := by
  apply Work.checked _ 0x74cae54d56a8e7865acc9b32e991b23b48
  decide +kernel

theorem part_lllllrrrllllrll : start.l.l.l.l.l.r.r.r.l.l.l.l.r.l.l.ok := by
  apply Work.checked _ 0x756a2cd8f56b09c6c3c65d8ec346ad64f1c678d9c3c723607c536ad641d8f076353c4d1cdac3b0ec783d696b4867b50c39cec87741e31da356a9ab543b1b4da0f1ce1a1e32e6730d5e3337191dc3c34ec7878c6d368cdc6035ac6d6365ad3039bb07703ae8761d8c6cad94d56ca35a6b435a9ad103b15ac763c3359a3d368761e3c1acc0ea6d356b41dc0ec7866b4d68a0
  decide +kernel

theorem part_lllllrrrllllrlrlll : start.l.l.l.l.l.r.r.r.l.l.l.l.r.l.r.l.l.l.ok := by
  apply Work.checked _ 0x74dac366aa9a5a9aa6ab5356a0d8
  decide +kernel

theorem part_lllllrrrllllrlrllrl : start.l.l.l.l.l.r.r.r.l.l.l.l.r.l.r.l.l.r.l.ok := by
  apply Work.checked _ 0x1cf0bb4635c9365ec3e09ada4d96cb99cc40
  decide +kernel

theorem part_lllllrrrllllrlrllrrl : start.l.l.l.l.l.r.r.r.l.l.l.l.r.l.r.l.l.r.r.l.ok := by
  apply Work.checked _ 0x6cd8e9d0d96b1dc3c363660d69b1b4f1968369b874d83671b36359b0f687b07c3869e8f43d1e8306cd69b362d9b1073669b346ab9c690f5b280d78f0c6d64d5ce358d06d4e9b66981d8f06d3566ca3ad50d9a66c763c39c72358d86b4cd8d5cc6b1a9b06acd666359acc83c786d36366c0734db83636b478396d3366613b1e1a6e6d0f683c70732ec786c6cd8e70d0db866d8f0d66a6b46cc0369c9d4e6d680da9d5d41d3b074ec39c3599b31cb90d366b18d59b19399a6b19ccd35a26b4d8b6643696b49a9ad6935b200
  decide +kernel

theorem part_lllllrrrllllrlrllrrr : start.l.l.l.l.l.r.r.r.l.l.l.l.r.l.r.l.l.r.r.r.ok := by
  apply Work.checked _ 0x73639a3a70dd26d0e673366984d99cc6ec5a36b078f0cec669b34cd0e69cdc1ce1b34d59ab00d972726aec4e6da80d99ce3364d68eb4786c46ad59ac6b20d9731b526d1acd539c6b1a6b346d36636361b3348d9b4d04
  decide +kernel

theorem part_lllllrrrllllrlrllrr : start.l.l.l.l.l.r.r.r.l.l.l.l.r.l.r.l.l.r.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.l.l.l.r.l.r.l.l.r.r (by decide +kernel) part_lllllrrrllllrlrllrrl part_lllllrrrllllrlrllrrr

theorem part_lllllrrrllllrlrllr : start.l.l.l.l.l.r.r.r.l.l.l.l.r.l.r.l.l.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.l.l.l.r.l.r.l.l.r (by decide +kernel) part_lllllrrrllllrlrllrl part_lllllrrrllllrlrllrr

theorem part_lllllrrrllllrlrll : start.l.l.l.l.l.r.r.r.l.l.l.l.r.l.r.l.l.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.l.l.l.r.l.r.l.l (by decide +kernel) part_lllllrrrllllrlrlll part_lllllrrrllllrlrllr

theorem part_lllllrrrllllrlrlr : start.l.l.l.l.l.r.r.r.l.l.l.l.r.l.r.l.r.ok := by
  apply Work.checked _ 0x6d939b643a6e83c6399b1b63b0e61ab65a8d72e641b339c6c36b1b2f1973320753639b03c786c6e36c6c3c6ce0d9c1ce4e73a0e70da69d4db06b4d5a8d9366ad51b35a06cd99ce00ec761a6ad98e6d5a0da9ba0f1e078ccf1ce1b468e6e8770731d36d0d9ab51ad5a839b1b636837386c036c9cda1d3740dab51cd8daa6d439ce0d98b669b32d935687359a1b53139726c6c5ad5321d6a35996b26ab5906d9a30
  decide +kernel

theorem part_lllllrrrllllrlrl : start.l.l.l.l.l.r.r.r.l.l.l.l.r.l.r.l.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.l.l.l.r.l.r.l (by decide +kernel) part_lllllrrrllllrlrll part_lllllrrrllllrlrlr

theorem part_lllllrrrllllrlrr : start.l.l.l.l.l.r.r.r.l.l.l.l.r.l.r.r.ok := by
  apply Work.checked _ 0x78aec53d46b5361e26c766733360d3ab66863d16834ecd3b459b063ad91723762b536ec9d91ce1d4ea09ecd8d9b047b2e44f56c887b25d9b08f64bad1027eb5133a63d66b09c74c11f4e33a984f56a20
  decide +kernel

theorem part_lllllrrrllllrlr : start.l.l.l.l.l.r.r.r.l.l.l.l.r.l.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.l.l.l.r.l.r (by decide +kernel) part_lllllrrrllllrlrl part_lllllrrrllllrlrr

theorem part_lllllrrrllllrl : start.l.l.l.l.l.r.r.r.l.l.l.l.r.l.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.l.l.l.r.l (by decide +kernel) part_lllllrrrllllrll part_lllllrrrllllrlr

theorem part_lllllrrrllllrrllll : start.l.l.l.l.l.r.r.r.l.l.l.l.r.r.l.l.l.l.ok := by
  apply Work.checked _ 0x7366366c6cd8c36b1b36366c683a6ccd991d3666a0e6763865b38db1c349ad4ad9b4cc646b4ad694d5b2874b32d653595aa356a6b40
  decide +kernel

theorem part_lllllrrrllllrrlllrl : start.l.l.l.l.l.r.r.r.l.l.l.l.r.r.l.l.l.r.l.ok := by
  apply Work.checked _ 0x6b35a39a6b4d0ee0da6ccd668760d9d1b35a5ad21bb06e3ad2d690f603a6bc61d368f8c6cd60739cda0732ec678c35acd878f0d3c7269e34d03674d5b3601e35cc3696b626b90e6d1ae4e839cb591ad2d9a4da5ad21da35a6b407633b1d8366c3c5dc3b06cf18f4c8770f0f53a879c0ec78763b06d38b5a6b4720371f13698d763c1b34c0ec78763c1b361ce9b43b83b8783b1e1d8f06d363369b183674d3a6879c1ad3ac6b3583cd81d8ec3b1d835a6b466b4d68c06cd68ec669acc7633b18d6980d6b1b4cdb36307367641cd97590eba06b4ccd6963659ad2c356a6ad435996b326ccb651ab535a00ec787626cd8770ec3b61d83b19e2762d0ed368770769b43b07743b0ec70d9b1680
  decide +kernel

theorem part_lllllrrrllllrrlllrr : start.l.l.l.l.l.r.r.r.l.l.l.l.r.r.l.l.l.r.r.ok := by
  apply Work.checked _ 0x6d8ec3747368760d9d8731b4e35d2e90e7603c5e7683b81d8e4ec4e6d86b9361d8e41e8f60f83761da4ece6306e9da40db8761b8d9ba60d9b3a06b5368d98e56d8b1ab946ae536803c6763c1b361ec70f169e2e4379d0ec1e38dba1d835b4c80
  decide +kernel

theorem part_lllllrrrllllrrlllr : start.l.l.l.l.l.r.r.r.l.l.l.l.r.r.l.l.l.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.l.l.l.r.r.l.l.l.r (by decide +kernel) part_lllllrrrllllrrlllrl part_lllllrrrllllrrlllrr

theorem part_lllllrrrllllrrlll : start.l.l.l.l.l.r.r.r.l.l.l.l.r.r.l.l.l.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.l.l.l.r.r.l.l.l (by decide +kernel) part_lllllrrrllllrrllll part_lllllrrrllllrrlllr

theorem part_lllllrrrllllrrllr : start.l.l.l.l.l.r.r.r.l.l.l.l.r.r.l.l.r.ok := by
  apply Work.checked _ 0x1cbb18ec78763b03e31acd686ee1d83c5a78d3c40dae4768e9acd603b1e1d8f078db0ec366d876078cd8f169e2d0e6f0761cdc3b076369c3c636d1b5361e39806b4f176236b478cf18d69cb403b1acd986b4b5ac4d6c87366a35c9b41d366c8d696b326b643b46b380
  decide +kernel

theorem part_lllllrrrllllrrll : start.l.l.l.l.l.r.r.r.l.l.l.l.r.r.l.l.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.l.l.l.r.r.l.l (by decide +kernel) part_lllllrrrllllrrlll part_lllllrrrllllrrllr

theorem part_lllllrrrllllrrlr : start.l.l.l.l.l.r.r.r.l.l.l.l.r.r.l.r.ok := by
  apply Work.checked _ 0x75b1b360f613b5a1e23b36366c1a768c3ad8799cc733983476c3b34d9b047a3b36366c139d5ac20
  decide +kernel

theorem part_lllllrrrllllrrl : start.l.l.l.l.l.r.r.r.l.l.l.l.r.r.l.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.l.l.l.r.r.l (by decide +kernel) part_lllllrrrllllrrll part_lllllrrrllllrrlr

theorem part_lllllrrrllllrrrlll : start.l.l.l.l.l.r.r.r.l.l.l.l.r.r.r.l.l.l.ok := by
  apply Work.checked _ 0x6cd936cc6b4d9b1836a7359a8366d86cd366b41ad33698e5729a9ab94da069ace5a8d699ab4d426b53a29b638e6d1cda0d5b4e390cd9b1ce1b35a366b41b4cd35a6b184d672d1c5acd65ad30da886b539ad0dd0d6996a6a9ab54d5a86ab4d4d5a6b40b5a66acd3544d59acb5453b1d86c6b4d62d16cd63b0d36696274b4d3958b5666a40
  decide +kernel

theorem part_lllllrrrllllrrrllrlllll : start.l.l.l.l.l.r.r.r.l.l.l.l.r.r.r.l.l.r.l.l.l.l.l.ok := by
  apply Work.checked _ 0x6cd363664d66cd1ad8cee30359b29b4d997640d9d86d3b06b4cda63569a6b4d606b274e8d59aa346d4e8d278cec635728d3b1d1d8e1aad991a35cb1d1a6cb533074ec3a760d69a6d361acd366835399ab518d5a9b193b19d8c6b4674ce98d68c72cd358cd5a7180
  decide +kernel

theorem part_lllllrrrllllrrrllrllllr : start.l.l.l.l.l.r.r.r.l.l.l.l.r.r.r.l.l.r.l.l.l.l.r.ok := by
  apply Work.checked _ 0x1ce4f3a0d9b1b1cd89d368e9a7340d66b5a83a6ce91cda3599acd63413b8761ce743ce06cb9367587b01d8f0e74e879d03c787363b06d3393572c6b46b53a03ce1abd2741b635b30d5a6a6c6b34d635680366c6c738d89acd68e99cc6c6cd06ccd8db135ad1b635a06d6ca36b6506cd8db139a35a9ad1b363364d53666c9a826ce66cc3b839cd61d83675a5a1ec1bad2d0f5a0356ce61b6635b381b8db1ad981ce743b81b66c3b43b34760d99acc6cb46b4d686cd98d68da6d01b38e8d6c6b4e1cd835a6b46d5a35b035ac6d86ccd3535a365a6a6b400
  decide +kernel

theorem part_lllllrrrllllrrrllrllll : start.l.l.l.l.l.r.r.r.l.l.l.l.r.r.r.l.l.r.l.l.l.l.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.l.l.l.r.r.r.l.l.r.l.l.l.l (by decide +kernel) part_lllllrrrllllrrrllrlllll part_lllllrrrllllrrrllrllllr

theorem part_lllllrrrllllrrrllrlllrl : start.l.l.l.l.l.r.r.r.l.l.l.l.r.r.r.l.l.r.l.l.l.r.l.ok := by
  apply Work.checked _ 0x7366c3a66b63836d1ada60d5ccd46c73394e6c786b938e90da1b4cd6b34706d4cd5b3470e5b4c0d66cc6ce6339c6e1a1b4da66cd8c1d8f0da71c8ec761b36343639ac761ab64d68d9b06d63b0d6a6b1b306b0e59a6ce398e661b1b2e4d6355b31ab0d83666b1a7334d6346b58cd66b180
  decide +kernel

theorem part_lllllrrrllllrrrllrlllrr : start.l.l.l.l.l.r.r.r.l.l.l.l.r.r.r.l.l.r.l.l.l.r.r.ok := by
  apply Work.checked _ 0x763c39b8760f38761d35b0da73437473680e678f06cd4f1c6d339073c37279e039c6cb91b3b0e5c99ae4e00d78c763c39b87606f18d6cd0f19dc3b06cd3c71b4cd00e6ec1cdc1e3c1b34d9b0d6d38733668356b46d8e666c0ea73b073740733639b1e1b8e39c1e3c399839a73741cf06cd39b60d66cc6a6cd9c35a0e69cdc1b8d36c6e0078f0d39cd61d8770f036678ce58d9a1cdc3e0f18ed1d86b66368da70770ec366c73800
  decide +kernel

theorem part_lllllrrrllllrrrllrlllr : start.l.l.l.l.l.r.r.r.l.l.l.l.r.r.r.l.l.r.l.l.l.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.l.l.l.r.r.r.l.l.r.l.l.l.r (by decide +kernel) part_lllllrrrllllrrrllrlllrl part_lllllrrrllllrrrllrlllrr

theorem part_lllllrrrllllrrrllrlll : start.l.l.l.l.l.r.r.r.l.l.l.l.r.r.r.l.l.r.l.l.l.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.l.l.l.r.r.r.l.l.r.l.l.l (by decide +kernel) part_lllllrrrllllrrrllrllll part_lllllrrrllllrrrllrlllr

theorem part_lllllrrrllllrrrllrllr : start.l.l.l.l.l.r.r.r.l.l.l.l.r.r.r.l.l.r.l.l.r.ok := by
  apply Work.checked _ 0x1ccd8e9d0ec787363b06b63a1cdc3b0d9b361d83c67631cad0366c6c6bc6393b1c763b06b20d9b1d3a1ce6c3b0ee1d835a6c366cd98761b39ac3b078cd3581b34d8ec678c69d8f0ec63503b361d9c1e61b36366c369d86e1b3ad0f606ad1ba363d1e835a0738eb435a6b46cd8cd9b181d938ec366c6cd61cecb43d83d9687b035a3d1e87a3d81a836746b4d68d9b16cd880
  decide +kernel

theorem part_lllllrrrllllrrrllrll : start.l.l.l.l.l.r.r.r.l.l.l.l.r.r.r.l.l.r.l.l.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.l.l.l.r.r.r.l.l.r.l.l (by decide +kernel) part_lllllrrrllllrrrllrlll part_lllllrrrllllrrrllrllr

theorem part_lllllrrrllllrrrllrlrl : start.l.l.l.l.l.r.r.r.l.l.l.l.r.r.r.l.l.r.l.r.l.ok := by
  apply Work.checked _ 0x1d3b0e9c726e8e6c0da6cd8d90e71b4e6d304da726d939b606d3b0733636c4da721ccd9b8c7398235b1b1cc9b358d9e1ad33698368db26d35a61b436991b34d8d993669cd86ad934d6c9b41cd39b0d9a6cd81acd61ad365a6a35a6ad350d86b4d99b23882
  decide +kernel

theorem part_lllllrrrllllrrrllrlrr : start.l.l.l.l.l.r.r.r.l.l.l.l.r.r.r.l.l.r.l.r.r.ok := by
  apply Work.checked _ 0x1e4da3b868ec9cd475b1b0e437926ec90e71a6cd8e64736356b4c13c69b1e6b434ec61ccf4d85d88d7669b0bb1078dc3b0da6cd8733b1a1ba3730399d8f072b699c839c726e39c1b363669366c7634d9a073c3a760d699d31acd366803b26d4766c6c346d4d8ecb61a1bb24dd921ad3a3635b135a723a746b4d359a09d9ac33c63ad866c35d69b0bb11bb361788366c6cd86b98e71b1b06cd68d9b2d06d939d83a6e0763b0ec7835a6b19b4d8c1b363669366c73398d3660d9b1b26b6366b03a761ce86b2e4d5600e9d19d3a358e9d868d68d6b46b5ca1ad11ccce9d869d3a346b46d6a8dad43620
  decide +kernel

theorem part_lllllrrrllllrrrllrlr : start.l.l.l.l.l.r.r.r.l.l.l.l.r.r.r.l.l.r.l.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.l.l.l.r.r.r.l.l.r.l.r (by decide +kernel) part_lllllrrrllllrrrllrlrl part_lllllrrrllllrrrllrlrr

theorem part_lllllrrrllllrrrllrl : start.l.l.l.l.l.r.r.r.l.l.l.l.r.r.r.l.l.r.l.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.l.l.l.r.r.r.l.l.r.l (by decide +kernel) part_lllllrrrllllrrrllrll part_lllllrrrllllrrrllrlr

theorem part_lllllrrrllllrrrllrr : start.l.l.l.l.l.r.r.r.l.l.l.l.r.r.r.l.l.r.r.ok := by
  apply Work.checked _ 0x1b36363a4db1ac793c83a71cd3686cdc873a36709b39c35a6ce5a0d763b06b631ce3a760d9b1d40366738d1b8cea733586d1b63a20f279c3c3b446cd397268e71a9ab64e35a70e504e71d3a1cdc1b3636d0f31c9aec7835b183b1b1b4e9c81ce3a746c39c7360e798761b36366c3672d1d46cd63a81b8ed0d69d1ad8cd9b1807a3c39e83a7c7076a3ab641e3b1da80e6d86da1ae4da369c1b68d9cc39b60da66ad93872d91cb6935c80f19f0f81e9d83a36cc4f8c75875b139b8e01b4e6e0e9c6c9cec399e603966a6a6ad4d686cd8ea39367468d535b19a6cd8e391cae5800
  decide +kernel

theorem part_lllllrrrllllrrrllr : start.l.l.l.l.l.r.r.r.l.l.l.l.r.r.r.l.l.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.l.l.l.r.r.r.l.l.r (by decide +kernel) part_lllllrrrllllrrrllrl part_lllllrrrllllrrrllrr

theorem part_lllllrrrllllrrrll : start.l.l.l.l.l.r.r.r.l.l.l.l.r.r.r.l.l.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.l.l.l.r.r.r.l.l (by decide +kernel) part_lllllrrrllllrrrlll part_lllllrrrllllrrrllr

theorem part_lllllrrrllllrrrlrl : start.l.l.l.l.l.r.r.r.l.l.l.l.r.r.r.l.r.l.ok := by
  apply Work.checked _ 0x1b5b0d9b1b36239b19e27363698dc45b36364d9b1366c6b1ae4c6d8da3a60c6acd5a2d56b2436c6cd8d9b186b4d68b9c5a738b99135a5b358836b1b34d9a47368d726d0dc7239b46ad6c4db486e372702d9ad1ad1ad8b5a935a1b635a35d26d06cd358d66c5ad26cb50da6b46cb64e5a8135a69ad98d85ad3535a6b2e421b4d66cd30d69b4d173a393993b1689ad8b59ac40
  decide +kernel

theorem part_lllllrrrllllrrrlrrll : start.l.l.l.l.l.r.r.r.l.l.l.l.r.r.r.l.r.r.l.l.ok := by
  apply Work.checked _ 0x6da39b839b836cd1b6b07360d9b1b3661ad8d3c6763c1b4c1b4d6c3674d06cd8d99b0d66d31cdc3c3c636731ac0d69b346d3c666a039b8761e3c1b6369b0ec730e6c6d3878e606b4f19e3c0db346cd8d673936036d8736b60378cd1d35b34d81d4e6d980dc6b986b63366b18e5b487368d6d26b41cd68d9b3638366678e4d3668d686ad66b1c0dc6b661ab66c636d200
  decide +kernel

theorem part_lllllrrrllllrrrlrrlrl : start.l.l.l.l.l.r.r.r.l.l.l.l.r.r.r.l.r.r.l.r.l.ok := by
  apply Work.checked _ 0x1b6639b43a736a0e6e1cdc0dc6b46b3359b31c35a1cd6c35ad31b906d936c366ccd61b43a6d86d63680e786c74e686d9a278cd8ec761cdc39b80dacd61b369ce406cce636935e3c3986d35b4d80738d4db46b983669b35871b368e1ca6b58cd99cce5870d96cc0d6c6c6a6cd9ac359b306cd635a35b30d9b31ce46d835936699b1cd8f0d99cc39e1ccd0d6b06ccd66b1c00
  decide +kernel

theorem part_lllllrrrllllrrrlrrlrr : start.l.l.l.l.l.r.r.r.l.l.l.l.r.r.r.l.r.r.l.r.r.ok := by
  apply Work.checked _ 0x1b398d99cd360d5b358763c398d66cd035b1b361b68d9a6b603669b63a3986d63667393636681ab99b0e6b59b00ec69cc766c3723b86874da3b868d9b27364769b0e7206b4db0d9a7370366c6b583669b363646e35b20733998f1a71d730d3c60ec71cd8f06d387363b0d9ce1b361cdb03678c6b9601cda3c6e8c3c7390dce61b60d59b274d9987669ace0ec721ce6a3d1e30366e1cf06cf0d9e0da66d31b339c06b639368da6d1ad3369a039a6c74e1d5b360d3b463d1a6c1e38d8f19e3872b99836cd1cdb0753741b63b0763c3b1d835a6c726d368d9b000
  decide +kernel

theorem part_lllllrrrllllrrrlrrlr : start.l.l.l.l.l.r.r.r.l.l.l.l.r.r.r.l.r.r.l.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.l.l.l.r.r.r.l.r.r.l.r (by decide +kernel) part_lllllrrrllllrrrlrrlrl part_lllllrrrllllrrrlrrlrr

theorem part_lllllrrrllllrrrlrrl : start.l.l.l.l.l.r.r.r.l.l.l.l.r.r.r.l.r.r.l.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.l.l.l.r.r.r.l.r.r.l (by decide +kernel) part_lllllrrrllllrrrlrrll part_lllllrrrllllrrrlrrlr

theorem part_lllllrrrllllrrrlrrr : start.l.l.l.l.l.r.r.r.l.l.l.l.r.r.r.l.r.r.r.ok := by
  apply Work.checked _ 0x1cec39e839b8366c6cd874da3cc6b60735b0d9d36035b1b361d3a1d36c3a790733670e71b4d835cf06d31ba3660d9b1b398798e4d763c1b4c036786e8ec7839ced01b635a6c3b1b30e6c6d2d6c635a1cd8d726d01cce70ec71e26ec3b1da0369cd872d34d69b06cd39b43699b31a9b2da635a00ec761cdc3b07370ec3a6b61b4e9a1b8dc06ee1d83c69c9d8da70f1a0dc5cf1d6c0f3c06d8da70ec68e6d872da4d686d8d69c00
  decide +kernel

theorem part_lllllrrrllllrrrlrr : start.l.l.l.l.l.r.r.r.l.l.l.l.r.r.r.l.r.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.l.l.l.r.r.r.l.r.r (by decide +kernel) part_lllllrrrllllrrrlrrl part_lllllrrrllllrrrlrrr

theorem part_lllllrrrllllrrrlr : start.l.l.l.l.l.r.r.r.l.l.l.l.r.r.r.l.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.l.l.l.r.r.r.l.r (by decide +kernel) part_lllllrrrllllrrrlrl part_lllllrrrllllrrrlrr

theorem part_lllllrrrllllrrrl : start.l.l.l.l.l.r.r.r.l.l.l.l.r.r.r.l.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.l.l.l.r.r.r.l (by decide +kernel) part_lllllrrrllllrrrll part_lllllrrrllllrrrlr

theorem part_lllllrrrllllrrrrl : start.l.l.l.l.l.r.r.r.l.l.l.l.r.r.r.r.l.ok := by
  apply Work.checked _ 0x6d66c3d35a1d8766c6cd83b07663b0ecc760763b6386cc3c7a760c3b6361b3666d93686cda835a6d1d307a6d0ecd8d9cc1a839d1e4d4f361874ec3b26a766c206acd8d9a35669a0ecd61acd639e26d1d8ed8d6c137621e3d3a13723b1d6c6b609bb10359a6ad03b1d9a6cd0f0eb3584ecc761d930eb346cdcc9b646e64f3886d4ea0d669a875ac3b36399b0474d9b993ce23b27643a9d41a8dd9b1b36086e3b26a766c235d92ecd840d69a87a3673b34d9a13d88f5a6b4270dd9b1b3609ec47ad35a13c810
  decide +kernel

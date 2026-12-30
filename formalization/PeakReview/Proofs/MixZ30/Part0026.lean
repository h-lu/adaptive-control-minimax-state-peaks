module

public import PeakReview.Proofs.MixZ30.Part0025

/-! Mixed root zero, proposed leaf ranks 28073451 through 28095329. Every instruction is checked by kernel reduction. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Fast.M0

set_option maxHeartbeats 40000000
set_option maxRecDepth 32768

theorem part_lrrrrllrlrrrrrrrlrl : start.l.r.r.r.r.l.l.r.l.r.r.r.r.r.r.r.l.r.l.ok := by
  apply Work.checked _ 0x7713c5b689e33b461cb935c8735ac39ad35a0dad87366b036c3c6da1e36d0703ce26da2dad84db466d6c30f1789cbc436a6b4d5a1b58d69b2d07359ad0da9ad35681b61b6a39ab5a0db46d5ad0360396cd8738f1c36d9b06db360366c6e376036d1cd6c1adc1ce36cd86d9b01cf0d8d9d8ed006cb71b1b0db471b5b0e1cdb360db46d9b01ccf18dd873b01cd9ac36a6b35a0e6b61cd9b039e1b66c36cd80db46d6c1b8db41b3ad1d6800
  decide +kernel

theorem part_lrrrrllrlrrrrrrrlrr : start.l.r.r.r.r.l.l.r.l.r.r.r.r.r.r.r.l.r.r.ok := by
  apply Work.checked _ 0x1b8e3c75b06c3a66b35a361ce46dc386cd8cd9a6cd1b0d69ad8c366b4d873903786c7d90f5b303986ce6366c36b646b4d68366b1b1ccd366730d9b0369ad86d66b06d3366b1b40ec67663c1b361d9b1b1b8d8d9b035a6b41ad35a36366731b33986cd81b36366c3d1acd8366c67334e66c366c00e96e363872e4da5c87a3ad8378371b0db361b66cc1b8dad81ced837a035ad8e1e1b931b4cd66b46c36b60d6b631e00
  decide +kernel

theorem part_lrrrrllrlrrrrrrrlr : start.l.r.r.r.r.l.l.r.l.r.r.r.r.r.r.r.l.r.ok :=
  Work.join start.l.r.r.r.r.l.l.r.l.r.r.r.r.r.r.r.l.r (by decide +kernel) part_lrrrrllrlrrrrrrrlrl part_lrrrrllrlrrrrrrrlrr

theorem part_lrrrrllrlrrrrrrrl : start.l.r.r.r.r.l.l.r.l.r.r.r.r.r.r.r.l.ok :=
  Work.join start.l.r.r.r.r.l.l.r.l.r.r.r.r.r.r.r.l (by decide +kernel) part_lrrrrllrlrrrrrrrll part_lrrrrllrlrrrrrrrlr

theorem part_lrrrrllrlrrrrrrrr : start.l.r.r.r.r.l.l.r.l.r.r.r.r.r.r.r.r.ok := by
  apply Work.checked _ 0x7366726d8f0d983747386e1e5b49cb643d3a03b2736d0d8dc70dc6b66366c1b4e61b6d0e073c5d89cce61ae4d686d6c2e6b6136d19cd6c30f1789cbc4036ccc768dad0f475cc0dc6e0dc6bc1e673836d9b01b363d1d73006ccb5a6d1b383761aeb41e673836e33c701b363d1d7301cb5b1c368eb475a1b6c71ce0db638e700dc9c738eb475b000ed38e4d9c66d381dc8dc6c6c79726b90ec07666cdc360db363635a73706d3600
  decide +kernel

theorem part_lrrrrllrlrrrrrrr : start.l.r.r.r.r.l.l.r.l.r.r.r.r.r.r.r.ok :=
  Work.join start.l.r.r.r.r.l.l.r.l.r.r.r.r.r.r.r (by decide +kernel) part_lrrrrllrlrrrrrrrl part_lrrrrllrlrrrrrrrr

theorem part_lrrrrllrlrrrrrr : start.l.r.r.r.r.l.l.r.l.r.r.r.r.r.r.ok :=
  Work.join start.l.r.r.r.r.l.l.r.l.r.r.r.r.r.r (by decide +kernel) part_lrrrrllrlrrrrrrl part_lrrrrllrlrrrrrrr

theorem part_lrrrrllrlrrrrr : start.l.r.r.r.r.l.l.r.l.r.r.r.r.r.ok :=
  Work.join start.l.r.r.r.r.l.l.r.l.r.r.r.r.r (by decide +kernel) part_lrrrrllrlrrrrrl part_lrrrrllrlrrrrrr

theorem part_lrrrrllrlrrrr : start.l.r.r.r.r.l.l.r.l.r.r.r.r.ok :=
  Work.join start.l.r.r.r.r.l.l.r.l.r.r.r.r (by decide +kernel) part_lrrrrllrlrrrrl part_lrrrrllrlrrrrr

theorem part_lrrrrllrlrrr : start.l.r.r.r.r.l.l.r.l.r.r.r.ok :=
  Work.join start.l.r.r.r.r.l.l.r.l.r.r.r (by decide +kernel) part_lrrrrllrlrrrl part_lrrrrllrlrrrr

theorem part_lrrrrllrlrr : start.l.r.r.r.r.l.l.r.l.r.r.ok :=
  Work.join start.l.r.r.r.r.l.l.r.l.r.r (by decide +kernel) part_lrrrrllrlrrl part_lrrrrllrlrrr

theorem part_lrrrrllrlr : start.l.r.r.r.r.l.l.r.l.r.ok :=
  Work.join start.l.r.r.r.r.l.l.r.l.r (by decide +kernel) part_lrrrrllrlrl part_lrrrrllrlrr

theorem part_lrrrrllrrllll : start.l.r.r.r.r.l.l.r.r.l.l.l.l.ok := by
  apply Work.checked _ 0x1ba2d6b3a6684e972b98e88d6da27650ecdc17a66c73a360c6cd8b6ad611cbab91396e20ecd8d36718d9b1a6cd8c1d9ad1b1b35a361b3636366c6c06b63a36355ccb50d9c673335369b1a6b4d8d01b743873669ccd86d3363b1c6c1b568d566d333940ec4766c66d8c6cd8cd983b3636366c6c366c6c6cd80db38ce64d9c673306b66c69b3631b3634d9b180db1d83cccd61d9b1b86ce306d5a6cb90ecd8ce66366c66d8c074e03c99ab5357286b66b138f261e94ae9726ccd91d44e8e56e5c8a72a3969cc6b585b4d8d8d699a6b4d68d69d031b62d5ad1d446ace2e719acd9a1396d63203966b6938e9172da4f23a6366c5b36274b5b11ad3748278cb792d10
  decide +kernel

theorem part_lrrrrllrrlllrl : start.l.r.r.r.r.l.l.r.r.l.l.l.r.l.ok := by
  apply Work.checked _ 0x1cadad14bd4a4d9b1d16b635a3574cd09d2e51b2b5a6b46d13ca0ea2d5a9ad91d586cb64d9cc8d6ad41cb7116ae9748e365b29ccb6646d5a83c89b3993674c356a6ce33664366cc9b3a61ccb64d9b19b38c0dad1d1ad4d9b0dab5034d996ce274cda46ad4d996a1b32d9b13566cd88d96a6cd8cd9981b5a38d5a9ad91b56a0721b9725c88
  decide +kernel

theorem part_lrrrrllrrlllrrl : start.l.r.r.r.r.l.l.r.r.l.l.l.r.r.l.ok := by
  apply Work.checked _ 0x6cd8b9c4d9a36719b331ad36335a6c60d9b17389b346b4d8cda718d69ad1a6b4da340d996cd89ad3366c46cb5366673306ce2d9b135a66cd8c3666cc6cd8cd9980dc70d69b1b4ccd998d69b469ad368d06b4d8d69b19b4e31ad35a3635a6b4681b38b5b1365b2356a6ccce64366c5b3626cb646ccd936719b3301b63836699ad36335a6c635a6b469ad368d06cd335a6b469ad35a346b4d68d8d69ad1b01ad35a366c4d9b35a0d9b19b331b363366c60d69ad1b3631b366b41b363366c635a6c66d36301b63706cb5a6d1a6b4da31b368d366d18365ad35a3635a6b468d9ad1b1b35a360365b26cc6ce33998da6c66ce306cb64d98d9b19b38c6b4d8d35a6c6036c703969b1b31ad8b6936c5b62396c9cb904
  decide +kernel

theorem part_lrrrrllrrlllrrr : start.l.r.r.r.r.l.l.r.r.l.l.l.r.r.r.ok := by
  apply Work.checked _ 0x6cd68d9d0d9b0d99a9b38ce6435a5ce26cd1b33366366c66cd8c0d749b3a61d586cd698d9ad30d59ccb640e4e71cc6c6ad5a1acd8d999cc9b4d8ce6606ad6335a6749b4e8e9d06d5a07236666ce3364d9b19ccc1b33366c66cd8c6d363366c606cd8d8d5a732d435a66ce26ce61b33399366c66ce301ce1ad96a6ccd435b38ce66366c6738c0d66c6b5873a398d8e65a9cccd90390da669b4b5b135d235c9d04
  decide +kernel

theorem part_lrrrrllrrlllrr : start.l.r.r.r.r.l.l.r.r.l.l.l.r.r.ok :=
  Work.join start.l.r.r.r.r.l.l.r.r.l.l.l.r.r (by decide +kernel) part_lrrrrllrrlllrrl part_lrrrrllrrlllrrr

theorem part_lrrrrllrrlllr : start.l.r.r.r.r.l.l.r.r.l.l.l.r.ok :=
  Work.join start.l.r.r.r.r.l.l.r.r.l.l.l.r (by decide +kernel) part_lrrrrllrrlllrl part_lrrrrllrrlllrr

theorem part_lrrrrllrrlll : start.l.r.r.r.r.l.l.r.r.l.l.l.ok :=
  Work.join start.l.r.r.r.r.l.l.r.r.l.l.l (by decide +kernel) part_lrrrrllrrllll part_lrrrrllrrlllr

theorem part_lrrrrllrrllrl : start.l.r.r.r.r.l.l.r.r.l.l.r.l.ok := by
  apply Work.checked _ 0x1cda743b0e4bd454d99b31ad9173698f0e48d9d1b386ce1b385b35a366d0d9b0e6c709ccce663666cc2d69d1ad3a1d33a61b3610e572b4e274ac6ccae54d5a9d16cd8e348366b35872e1eaa25b638d9c8d9b31b61b56a3c0ea95cad99a3ca309b9c672e60d55b32ce51b2ce536669a6cd341ceab03c4e5ace1d4d5acd0c4359ac6b616ccd98d6cc26cd8d8b59ac6cd846b358d9b0b999d331b33661366c6b616ccd98d66b086d32e94d9c5ad388d69b45ab58d689b362d6c6b441b63c392e54d6b1ad616d38a399ad386cda61b8d85b35a70e6ac3926ccd9c3666cc2d9b1b361b3610f29d2a73a63b0e4bc54d66b1ad45b63c392039ab5a1e17526ad5a8d69b2b50e6b582e6ad61e10
  decide +kernel

theorem part_lrrrrllrrllrr : start.l.r.r.r.r.l.l.r.r.l.l.r.r.ok := by
  apply Work.checked _ 0x72b574ce91c4cfa529e4a8e972733986d685b3366366c35a6b4cd8274b6b4711aba70e2d99c9ce1b6684f5283a66b4c6ccd9d06b56a1ad3366c4d9d1b2356a6ccd981d4b5a6b4741c9cb4e6365a6cd0ed683aa9aab659aa189b3a364d9b0d99b26ce336660d9ad1ce26cd86cccd98da6c69b38c0d69b361b56a1b3664d9ad30d5a9b33640d9366c6c6cb536669b3306b4d8e666cc6b4d8d35a71a06b4e99d23a35a66b4c6ccd9d06ab65a81d88372a6b58e8ba536c6c5ad8e886b72a1d4bd2a395b68e271adad1483ca5ab97271b227a2b0
  decide +kernel

theorem part_lrrrrllrrllr : start.l.r.r.r.r.l.l.r.r.l.l.r.ok :=
  Work.join start.l.r.r.r.r.l.l.r.r.l.l.r (by decide +kernel) part_lrrrrllrrllrl part_lrrrrllrrllrr

theorem part_lrrrrllrrll : start.l.r.r.r.r.l.l.r.r.l.l.ok :=
  Work.join start.l.r.r.r.r.l.l.r.r.l.l (by decide +kernel) part_lrrrrllrrlll part_lrrrrllrrllr

theorem part_lrrrrllrrlrllllllll : start.l.r.r.r.r.l.l.r.r.l.r.l.l.l.l.l.l.l.l.ok := by
  apply Work.checked _ 0x1dc3b0f3b41e0ed878768f0733ad4780ee8dad0761eb4799d8c0f3c07669ad35c0ed83ad58760f4adb147a8759c67334d9b0d0ead99a00d6a72b4da717286ccd98d6c9d1d31cb93573235a7406b3671b0ea359b36361aadc997280
  decide +kernel

theorem part_lrrrrllrrlrlllllllrl : start.l.r.r.r.r.l.l.r.r.l.r.l.l.l.l.l.l.l.r.l.ok := by
  apply Work.checked _ 0x6d339c39c36676a3ad81b3836a5b58c6e45ae4c9acd8cd66c6c3a5acd68c3365b4c6e91836678d873c1b33b61b360dc7606ccb99395cc8e65cc9ab9435b1b16d3626cd8cb6c711b32d9b136996d320366c6b1e3d43a790d9b06ab5b5265d287334d8d9cc6d87a8f06d8da39c0e5c95ca6ad68cd9ad1c397522ea5b5a31e440
  decide +kernel

theorem part_lrrrrllrrlrlllllllrr : start.l.r.r.r.r.l.l.r.r.l.r.l.l.l.l.l.l.l.r.r.ok := by
  apply Work.checked _ 0x7ad1d682bab58e6699ce36341db26d6981d6a3ad03d68eb415d66b1ce363639c6c6c0f366c68e73363603ab51d5a80eb4e99d30d69d38ec76035d31d86cec70d74c07b47275cc369d01f638ec70768e3b878399e381eb4761d8f03ac71e70ec1d8f0ed1d803ad35a743669cce63673007696cd89d0eb6c48eccb9998d6b621d5ac9b901d69d8f0ec7606b4e71d8e81b3a70d9d3a0d9ce1b34ec7403e6730d6c6d83cce61b36367300fb38761d8ec0ec71e70e8763b0eb475a03d8ec3b1d07638f31c3b1d8758eb00799c9d8e3b18e675a3c06cd3a71d38738ec76003b39c38e71ce1b0db16b621d9ce19b39c3872ec41e71b1a738d8d1b39c336738703ce34d39c6c68d9b19b39c3800
  decide +kernel

theorem part_lrrrrllrrlrlllllllr : start.l.r.r.r.r.l.l.r.r.l.r.l.l.l.l.l.l.l.r.ok :=
  Work.join start.l.r.r.r.r.l.l.r.r.l.r.l.l.l.l.l.l.l.r (by decide +kernel) part_lrrrrllrrlrlllllllrl part_lrrrrllrrlrlllllllrr

theorem part_lrrrrllrrlrlllllll : start.l.r.r.r.r.l.l.r.r.l.r.l.l.l.l.l.l.l.ok :=
  Work.join start.l.r.r.r.r.l.l.r.r.l.r.l.l.l.l.l.l.l (by decide +kernel) part_lrrrrllrrlrllllllll part_lrrrrllrrlrlllllllr

theorem part_lrrrrllrrlrllllllr : start.l.r.r.r.r.l.l.r.r.l.r.l.l.l.l.l.l.r.ok := by
  apply Work.checked _ 0x1de0e3da3ad81dc0f2da631e475a66b4d8762d73183b368d7480f5a3ad81de07b361d9b03d3a075b1c6cd8d874b6c43cb670f20eb4d8d9a6c3673871cce70d81d6c6b61ad8e36731c00d9cd1ce355b38ec93941b3a746d36c1e90ef0d06d3a61b3974e870d6c8d9ad8d9cc366c6ce7036c71b363ab01f475b072e9c03699ba5ad898ee92035b31da56a1ad66c356ad3a35a41b4bb1c0eea3ad187b267c676390ec07b31ad8d9a6b07935b1ad380f59b360ecd366c03ace8e51ecc7640d9ad5a86cd9729b2d69906b6d03d9c89eccd9b07c81dd0f921ad69d69943a681ce3a7a50e9b61e86b64c720
  decide +kernel

theorem part_lrrrrllrrlrllllll : start.l.r.r.r.r.l.l.r.r.l.r.l.l.l.l.l.l.ok :=
  Work.join start.l.r.r.r.r.l.l.r.r.l.r.l.l.l.l.l.l (by decide +kernel) part_lrrrrllrrlrlllllll part_lrrrrllrrlrllllllr

theorem part_lrrrrllrrlrlllllr : start.l.r.r.r.r.l.l.r.r.l.r.l.l.l.l.l.r.ok := by
  apply Work.checked _ 0x1f2b9c720f2f890e4f9d687273ad087d4944
  decide +kernel

theorem part_lrrrrllrrlrlllll : start.l.r.r.r.r.l.l.r.r.l.r.l.l.l.l.l.ok :=
  Work.join start.l.r.r.r.r.l.l.r.r.l.r.l.l.l.l.l (by decide +kernel) part_lrrrrllrrlrllllll part_lrrrrllrrlrlllllr

theorem part_lrrrrllrrlrllllrll : start.l.r.r.r.r.l.l.r.r.l.r.l.l.l.l.r.l.l.ok := by
  apply Work.checked _ 0x1ce34bb1c36c6cd8736878a7368f0d0d5b1cb64c6cf246cd8e70d6c6cd8366c6c68d6c6d8736c1cb64f203666cd8d86d5a1b38d9b1b0e569ae4e2e507394b5a6ce3987506d2d69b50e6d1c6a6e3520
  decide +kernel

theorem part_lrrrrllrrlrllllrlr : start.l.r.r.r.r.l.l.r.r.l.r.l.l.l.l.r.l.r.ok := by
  apply Work.checked _ 0x7669e38734366d61cb60f398e71c1b4eb5a63879036669cd539a8d99b1ad86cd1b8d8e63663671a0db46d686ccd9a3599b36360359ad2d51b34ec69d3501ad68d69ad0e6c1ba36364da9733636398d9935b1c67286d68da8d666cd8d86b33671a06d35535735340dac6cd61ad80ee29b358da760d9b079c536d1da741ce07c786d636b360770ed81e370e6d8371b80d69ad1ad35a1ba369d03f0f0db34d86d99a6c0ed61dac0e6d61b6a1b8dd01b4d8e5ad0e9b472d6836b1b35803b2dc46e38e635d1b81e785e3c23ad6635ad8876741da6d43b40799d386d8e8e0da8ece6e0d78d0d73439e1ceb9078ceb51c1b4db01b33937471b38079a3b34e70da1b30f8cf18759cc730d9c80
  decide +kernel

theorem part_lrrrrllrrlrllllrl : start.l.r.r.r.r.l.l.r.r.l.r.l.l.l.l.r.l.ok :=
  Work.join start.l.r.r.r.r.l.l.r.r.l.r.l.l.l.l.r.l (by decide +kernel) part_lrrrrllrrlrllllrll part_lrrrrllrrlrllllrlr

theorem part_lrrrrllrrlrllllrr : start.l.r.r.r.r.l.l.r.r.l.r.l.l.l.l.r.r.ok := by
  apply Work.checked _ 0x1f38e70e791dc87380f9c72738e700f1c3dc71ce1ce3607ce398e71ce01f38b643e540
  decide +kernel

theorem part_lrrrrllrrlrllllr : start.l.r.r.r.r.l.l.r.r.l.r.l.l.l.l.r.ok :=
  Work.join start.l.r.r.r.r.l.l.r.r.l.r.l.l.l.l.r (by decide +kernel) part_lrrrrllrrlrllllrl part_lrrrrllrrlrllllrr

theorem part_lrrrrllrrlrllll : start.l.r.r.r.r.l.l.r.r.l.r.l.l.l.l.ok :=
  Work.join start.l.r.r.r.r.l.l.r.r.l.r.l.l.l.l (by decide +kernel) part_lrrrrllrrlrlllll part_lrrrrllrrlrllllr

theorem part_lrrrrllrrlrlllr : start.l.r.r.r.r.l.l.r.r.l.r.l.l.l.r.ok := by
  apply Work.checked _ 0x7cce47b1c7621e666ce383b368761d98ec0d69ab95a1ad93a56a6d8f22da4079e91cb98f407b38d98763b0ec706ab6746726cda3398355ce35ad30cd98da7351b1b300f5a6d0ecb4d6b003ec53d8a3b361d879c3b0738e70e71cc1b2e64dc6e1cb916b989b636c35a71ad360d8da735860d6cb64d96c86d69cb641ad96c9b58b5b10eb3696d200f633b13ab960e71b1ce2768f0eb47600f98ec3b1d0f4d663a6b4d83639b46c366b31cc6cd80f1c7387389d66d866b36c30eb33660eb38d70759ac01ece4cec61d9b0ec3ce1d800
  decide +kernel

theorem part_lrrrrllrrlrlll : start.l.r.r.r.r.l.l.r.r.l.r.l.l.l.ok :=
  Work.join start.l.r.r.r.r.l.l.r.r.l.r.l.l.l (by decide +kernel) part_lrrrrllrrlrllll part_lrrrrllrrlrlllr

theorem part_lrrrrllrrlrllrlllllll : start.l.r.r.r.r.l.l.r.r.l.r.l.l.r.l.l.l.l.l.l.l.ok := by
  apply Work.checked _ 0x1ba8f0f2790f1c6c36c6b4d9721b635a6b41b6366cd1369b3621cd5ad0e9ab5a0db62736c40e5c95e4a6b35a335a6b470e5b48cda96b4d68c7910db1b4731b4e361ce3670d9b0e6ad68736b40d9ce1b361cdad0e7501b5a2dac63722e5c9c4d69ad1b1ad35a361b6335ad1866b4d68e35a6b46c3a5b5a30c0
  decide +kernel

theorem part_lrrrrllrrlrllrllllllr : start.l.r.r.r.r.l.l.r.r.l.r.l.l.r.l.l.l.l.l.l.r.ok := by
  apply Work.checked _ 0x1b39c35b0e6d68736c0d9cc6d1b6a37039c7386cd86cd8d69ad0d6c6cd81ce398d68e6b4d686b66c035a6b46c6cd68d86d8cd6c619ad35a335ad1c396d630c6b4d68d8d69ac6d0d69ad1b1ad35a360d8d69b1b1ad36361acd8cd69ad1b07036c6c7368db06d38dc6d06cd8d6c36c6cd87339c0d9b1b1b366c367301b632d9c4db196d323665b326ccb664366c6c66cd8d89b3638b66c711b36362db1b1366c716b63880
  decide +kernel

theorem part_lrrrrllrrlrllrllllll : start.l.r.r.r.r.l.l.r.r.l.r.l.l.r.l.l.l.l.l.l.ok :=
  Work.join start.l.r.r.r.r.l.l.r.r.l.r.l.l.r.l.l.l.l.l.l (by decide +kernel) part_lrrrrllrrlrllrlllllll part_lrrrrllrrlrllrllllllr

theorem part_lrrrrllrrlrllrlllllrll : start.l.r.r.r.r.l.l.r.r.l.r.l.l.r.l.l.l.l.l.r.l.l.ok := by
  apply Work.checked _ 0x1ec761d8ec1d8ec3b1d6073a3b1d0ec761d8ec06b363668db1b360da6d1d8ec0d99b31b636c1b6368ec7600f3398ec761d63b0399cc763b0ec7603666c6cd8db06d363b1d06cce6366c6c369b4763b003e63cc3b1d83b1da1d8ec0ec761d8e8763b0ec7603b361d6c1d9b0ecd81d8ec3b1d81d8ec3ad875b03b1d8763b00799cc766c3b360ec76073363b1da1d8ec075a3b0ecd8766c0ec798763b303b1d875a3b41d63ac3b1d7000db36336738636c5b36307673871ce39c386d8b66c6076663b330ecd8c766c60f38d8d39c668d9b19b36300
  decide +kernel

theorem part_lrrrrllrrlrllrlllllrlr : start.l.r.r.r.r.l.l.r.r.l.r.l.l.r.l.l.l.l.l.r.l.r.ok := by
  apply Work.checked _ 0x7b1d8766c3b30763b0f31d981d8ec3ad1d83b1d87663b301b363668d9b361b36703674e8369b1b361ad6c366b06d363b1d00f38ec70e9d1e63b0399d38763b0ecc7980e699b36636c1ae986cd36366c6d83674e803dc6e0f383b1d83b1d98763b03b361e70763b0763b383b1d80ece367079c7381d9b1b3360f336399cc0763b0ec760799cc3b3983b34d9a1d9c6cd80ec761d8ec01ec71d8c76743b3a0ec76074e3a63b361d9b0763b01e71b0ecd83ce366e079c6e03a74763a0ecd8766c1e71b383cce701d8ec3b1d66003b362d9b18d721d6c5b3631b9076698eccc3b62766c60eccce71b18d96cd880
  decide +kernel

theorem part_lrrrrllrrlrllrlllllrl : start.l.r.r.r.r.l.l.r.r.l.r.l.l.r.l.l.l.l.l.r.l.ok :=
  Work.join start.l.r.r.r.r.l.l.r.r.l.r.l.l.r.l.l.l.l.l.r.l (by decide +kernel) part_lrrrrllrrlrllrlllllrll part_lrrrrllrrlrllrlllllrlr

theorem part_lrrrrllrrlrllrlllllrr : start.l.r.r.r.r.l.l.r.r.l.r.l.l.r.l.l.l.l.l.r.r.ok := by
  apply Work.checked _ 0x1e5a7638e70eb1d8763b01ad3b1c6c763b0ec7600fb1c76383d8e3b1c03e718f38c1f389e7103acd639c6c71ce36381d66b1ce3634e71b1b01d4ea3ab503ad3a71b1d8e8ec7603ccd8e71ce807d8e3a70799cc07b31d983d93b20759ac738d8d8e71b1b03acd639c6c6c738d8d80ea751d5a80
  decide +kernel

theorem part_lrrrrllrrlrllrlllllr : start.l.r.r.r.r.l.l.r.r.l.r.l.l.r.l.l.l.l.l.r.ok :=
  Work.join start.l.r.r.r.r.l.l.r.r.l.r.l.l.r.l.l.l.l.l.r (by decide +kernel) part_lrrrrllrrlrllrlllllrl part_lrrrrllrrlrllrlllllrr

theorem part_lrrrrllrrlrllrlllll : start.l.r.r.r.r.l.l.r.r.l.r.l.l.r.l.l.l.l.l.ok :=
  Work.join start.l.r.r.r.r.l.l.r.r.l.r.l.l.r.l.l.l.l.l (by decide +kernel) part_lrrrrllrrlrllrllllll part_lrrrrllrrlrllrlllllr

theorem part_lrrrrllrrlrllrllllrll : start.l.r.r.r.r.l.l.r.r.l.r.l.l.r.l.l.l.l.r.l.l.ok := by
  apply Work.checked _ 0x74d69ad0e6d6839b62736c439b5a1cda87a4f20d9ce1b2d9396c86cd8d69ad06cd9a366c6cd84d9b1b3366c21b3635a6cb6435b1ad35a0d6c6b366c26d8d9b361036c5ad68c6e45d2dad1389ad35a3635a6b46c36c5b35a30d35a6b471ad35a361b62db1860d9ce1b361b6b43741b398db0f1e06cd8dc6e0d9ce0d6c6b4d686d8d69ad039c6cd86cd86d8d69ad0db1ad35a01b35a38d9ad1b0e5b62335ad19b35a3872e44d69ad1b1ad35a36c1b35a335a6b4706c6b4d68d8d69ad1b0d9b19b35a38340
  decide +kernel

theorem part_lrrrrllrrlrllrllllrlr : start.l.r.r.r.r.l.l.r.r.l.r.l.l.r.l.l.l.l.r.l.r.ok := by
  apply Work.checked _ 0x738d9c366c36c6b4d686d8d9b039c7386cd86d35a6b439ad80d9b1ce1b361b3635a6b4366c7339c06ce39c366c366c6b4d686cd8d9cc035a6b46c6cd68d86cd8cd9ac706c6b4d68d8d9ad1b0d6c66cd8c346b4da36366c6b8366c6c6d36360d6c35a6b46c6b4da36c1b35a3635a6b46c1ad0366c6d86d366c367381b3636366d86cd81b36398d9b1b361ce39c0d9b1b386cd8d9b0e71ce01b3638b6c6c4d9b196cd8c8d6c716ce26cd8cb6c64366c69c733386cd8d8cd9b1a706cd8d8cd9c6c6366c719b3636300
  decide +kernel

theorem part_lrrrrllrrlrllrllllrl : start.l.r.r.r.r.l.l.r.r.l.r.l.l.r.l.l.l.l.r.l.ok :=
  Work.join start.l.r.r.r.r.l.l.r.r.l.r.l.l.r.l.l.l.l.r.l (by decide +kernel) part_lrrrrllrrlrllrllllrll part_lrrrrllrrlrllrllllrlr

theorem part_lrrrrllrrlrllrllllrrll : start.l.r.r.r.r.l.l.r.r.l.r.l.l.r.l.l.l.l.r.r.l.l.ok := by
  apply Work.checked _ 0x7b1d8763b078ec39c1e3c3c760e71ce06cd8d9b0eb61b5b0366d1ce0d9b1b361d8db07368e700f63b0ec760ec761d8ec0f1c763b0763b0e760366c6c6cd8d86d68db41b4da3b1d81acd8d9b1b0db1b60db1b61d3b003e3b0e7839c73839c738738e703b1da1d8ec1ce39c1e3b0e7839c73807b4768763b073b0e76078ec3c760e71cec0766c3b360eb61d9b039d87383b4768763b41cec39c00f319e631d8cec61d9b18ecd8c3b49b6c41d8bb13a5d23cc6798c7633b180
  decide +kernel

theorem part_lrrrrllrrlrllrllllrrlr : start.l.r.r.r.r.l.l.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.ok := by
  apply Work.checked _ 0x7b361d9b0766b0ece60763b0e76075a3b43ad875b03b1d873b01b366c35a6cd836b4d61b666c0d9b1ce0d9b361b35a1d9b0db3606cda39c03d9b0eb43b398767303b1d8763b03b1d875b0eb60763b0ec760366c6cc6cd8d61b99b0dccd81b38e9d06cd8d8d9b1b0db361b66c0da6d1d3a00f5b0ecd83b1da0e71ce0ec76878ec1ce39c0ecd61d66b075b0ecd60738e7075b0ecd83b1da0e71ce01eb35a1d9b381d9ac3b4da0763b0e760766c3b360eb61d9c0ec761cec07669b360ecd8d9b03ad35a1d9a6b3603a761ce83acd61d9cc1d9ac3acd681cec39c00ee19e631e2f11d9b18ecd8c3c9d907633b13b17623b319e631d8bb180
  decide +kernel

theorem part_lrrrrllrrlrllrllllrrl : start.l.r.r.r.r.l.l.r.r.l.r.l.l.r.l.l.l.l.r.r.l.ok :=
  Work.join start.l.r.r.r.r.l.l.r.r.l.r.l.l.r.l.l.l.l.r.r.l (by decide +kernel) part_lrrrrllrrlrllrllllrrll part_lrrrrllrrlrllrllllrrlr

theorem part_lrrrrllrrlrllrllllrrr : start.l.r.r.r.r.l.l.r.r.l.r.l.l.r.l.l.l.l.r.r.r.ok := by
  apply Work.checked _ 0x1d9a74e8c6ae71875b0eb60eb61d9c0ec761d3b03b1d8763b0763b0e7803ec7618f3874763a1d8eb43b1d80f38c798e3b1c3b1e61d8ec00eec761b1ce30dd3a3639981ec71a738c74cd39c603a674c7670cece18758eb0ecd8c766c606e93748dd31ba40f9c63b30f1e1e3a1cf0e70738d8e71ce01f38c74e3a63b1d8763b01d98d9b1d8ec3b1d801db33661b5b303ccd36635b301d33a63b3867670c3ac758766c63b36303749ba46e937480
  decide +kernel

theorem part_lrrrrllrrlrllrllllrr : start.l.r.r.r.r.l.l.r.r.l.r.l.l.r.l.l.l.l.r.r.ok :=
  Work.join start.l.r.r.r.r.l.l.r.r.l.r.l.l.r.l.l.l.l.r.r (by decide +kernel) part_lrrrrllrrlrllrllllrrl part_lrrrrllrrlrllrllllrrr

theorem part_lrrrrllrrlrllrllllr : start.l.r.r.r.r.l.l.r.r.l.r.l.l.r.l.l.l.l.r.ok :=
  Work.join start.l.r.r.r.r.l.l.r.r.l.r.l.l.r.l.l.l.l.r (by decide +kernel) part_lrrrrllrrlrllrllllrl part_lrrrrllrrlrllrllllrr

theorem part_lrrrrllrrlrllrllll : start.l.r.r.r.r.l.l.r.r.l.r.l.l.r.l.l.l.l.ok :=
  Work.join start.l.r.r.r.r.l.l.r.r.l.r.l.l.r.l.l.l.l (by decide +kernel) part_lrrrrllrrlrllrlllll part_lrrrrllrrlrllrllllr

theorem part_lrrrrllrrlrllrlllrll : start.l.r.r.r.r.l.l.r.r.l.r.l.l.r.l.l.l.r.l.l.ok := by
  apply Work.checked _ 0x1b3369c6c73360e55b4b663c8b972643669ccdc396c1ad33a4e65b272b51ab64d680d6ccd1c6b66c3cad40
  decide +kernel

theorem part_lrrrrllrrlrllrlllrlrl : start.l.r.r.r.r.l.l.r.r.l.r.l.l.r.l.l.l.r.l.r.l.ok := by
  apply Work.checked _ 0x6d36c71b358ea8790d9cbb12366ccdb1d0d9d3a0d99b4e1b34e9d0355b333a471cad4d9b466b48ec06cd9cc6d86ce63674e074b72c700d9e5b624ee48356ac6b35a356ad4359ac6ad3666c83ab516ab596a3a06e35b1d51b36356ad072ea41b35a6ce1b363b1d81acd9c366731ce06ccb664d9cb919b36235b34366c5b389b358cd9b11ad366b00d9b363669d38366c6cd8e70359b2d1d586cb4e7168d5acd401ce5b624e79239b363366c639721b5b16cd8c7900
  decide +kernel

theorem part_lrrrrllrrlrllrlllrlrr : start.l.r.r.r.r.l.l.r.r.l.r.l.l.r.l.l.l.r.l.r.r.ok := by
  apply Work.checked _ 0x7cce9c1b3635cc1e6730d9b1b339c03d35b1d0d69b3636c03b398ec71d8e1e38eb1d80d9b1d38e9c3a74763b007574cec706aec71d8e00ece70e399ce1b0e96d8875b16ce70e1e9079c731b1ce39c361b36336738703ce363639c6c6c35b16ce70e00f99cc366c6b4e703b361ad365a738075a6cd8d9b0766c6cd80766c73398e71d8e81ace6731ce39c03ab9c76383ce398079c7386c738e70d86cd8cd9ce183b39c36399ce1b0db16cd8c0f38e70d8e71ce1b0e71ce1c738e70d81e71cc6c738e70d87339c3639c7386c00
  decide +kernel

theorem part_lrrrrllrrlrllrlllrlr : start.l.r.r.r.r.l.l.r.r.l.r.l.l.r.l.l.l.r.l.r.ok :=
  Work.join start.l.r.r.r.r.l.l.r.r.l.r.l.l.r.l.l.l.r.l.r (by decide +kernel) part_lrrrrllrrlrllrlllrlrl part_lrrrrllrrlrllrlllrlrr

theorem part_lrrrrllrrlrllrlllrl : start.l.r.r.r.r.l.l.r.r.l.r.l.l.r.l.l.l.r.l.ok :=
  Work.join start.l.r.r.r.r.l.l.r.r.l.r.l.l.r.l.l.l.r.l (by decide +kernel) part_lrrrrllrrlrllrlllrll part_lrrrrllrrlrllrlllrlr

theorem part_lrrrrllrrlrllrlllrrl : start.l.r.r.r.r.l.l.r.r.l.r.l.l.r.l.l.l.r.r.l.ok := by
  apply Work.checked _ 0x7336358d9cc6d86ea3c1b6363c703972716b4a6cd8cd6c70e5b630cdb19b631cb910d6c6b46d38dc6d836678d81ab535a3569d0da65b326d2b6646ccb99395ca035a78e36366c1dc95ca1b33a71b1ccd839572e938b5c940
  decide +kernel

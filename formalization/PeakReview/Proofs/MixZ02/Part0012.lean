module

public import PeakReview.Proofs.MixZ02.Part0011

/-! Mixed root zero, proposed leaf ranks 2099761 through 2121865. Every instruction is checked by kernel reduction. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Fast.M0

set_option maxHeartbeats 40000000
set_option maxRecDepth 32768

theorem part_llllllllllrrrrrrrrllrlll : start.l.l.l.l.l.l.l.l.l.l.r.r.r.r.r.r.r.r.l.l.r.l.l.l.ok := by
  apply Work.checked _ 0x1b38d5a6c366c6b4d8396cc6ccd9b035c9ae46d720d9a6b361ad366c1ab64d99b306b6636c3a6b503a6b646c6ce1cd68d8d9c0d9c66ce26c6e3634d9b18d586b4ce4d68d9b1b1ad31acb506cce56a6c355a9b1b2d3653606ccd98d99b360d69b336606cb4d8d9c5a9b0d66c72d3583666cc6acd3569b03666cc6b36686b4d96c81ad4d99b30dad0d9b0da6ad46c6ce0366b46b4d9b073706da361cdb0e371c1ad359b239b43639b46c6c1b36359b0d66b1ab4d5839b474d6c0d9b1b33661b4d66b0366b46b4d9b0736c1b36c3703666cc6cd8d986b358d9a6cd81b4db06cd359a8e6d0d9b00f4669b68cd1b1ae4d6c8e3635a6b51c6c356a0
  decide +kernel

theorem part_llllllllllrrrrrrrrllrllrl : start.l.l.l.l.l.l.l.l.l.l.r.r.r.r.r.r.r.r.l.l.r.l.l.r.l.ok := by
  apply Work.checked _ 0x1d368cd9ac6da1cc35ad0dd26ba61c6ccd99a35a6a8d9b46ad681cb666c0
  decide +kernel

theorem part_llllllllllrrrrrrrrllrllrrl : start.l.l.l.l.l.l.l.l.l.l.r.r.r.r.r.r.r.r.l.l.r.l.l.r.r.l.ok := by
  apply Work.checked _ 0x6da39b5a0cf1b686399b346cd6686e3706cda3366b46e0369ad686d6359b33506e1cdac39b50c6d8d8d6c6cc359a7326cd398d9c60dc6e1b4e6b40e66c6c6b3535a6b0d9ce00
  decide +kernel

theorem part_llllllllllrrrrrrrrllrllrrrl : start.l.l.l.l.l.l.l.l.l.l.r.r.r.r.r.r.r.r.l.l.r.l.l.r.r.r.l.ok := by
  apply Work.checked _ 0x6ccda71b0d96b360e71b1acd8d86ccd6c6c0d9b1ad1ad35a1b38d91ad335a6366c36731ad8369b1b380d9d1acd6c1cb98d730d9b1ac1ad372366c6cb60da66d37072d987336366c036c99b2d98c6b66368d9c6ce186ccd66365a8d9b466cd346cb940d5b1b1b331accd46b64d686acd8d59a1ccd8d70d9b0d58d9b1b361c6ac3a71a6cc74da38d9983959a74cd1ab4d8d8d6a6680e99b931b4cd6c9b41b4da1b2d936672b343a6b506accd59a398d96a6ccd59a1ab5a80
  decide +kernel

theorem part_llllllllllrrrrrrrrllrllrrrr : start.l.l.l.l.l.l.l.l.l.l.r.r.r.r.r.r.r.r.l.l.r.l.l.r.r.r.r.ok := by
  apply Work.checked _ 0x1b58e8d6cd86b660d9c6cc66b36366c396839c6ccc6e35ac35b1b46cc0d69b3a46b536356cc72c0d66d1cb1cb635a36661b6373074cda6366cc1ab4d8d6c69b31b0d9b1cb358365b31b33569a035b1ad86c6b4d5b30dc1b366366cc39c35a9b2d986e80
  decide +kernel

theorem part_llllllllllrrrrrrrrllrllrrr : start.l.l.l.l.l.l.l.l.l.l.r.r.r.r.r.r.r.r.l.l.r.l.l.r.r.r.ok :=
  Work.join start.l.l.l.l.l.l.l.l.l.l.r.r.r.r.r.r.r.r.l.l.r.l.l.r.r.r (by decide +kernel) part_llllllllllrrrrrrrrllrllrrrl part_llllllllllrrrrrrrrllrllrrrr

theorem part_llllllllllrrrrrrrrllrllrr : start.l.l.l.l.l.l.l.l.l.l.r.r.r.r.r.r.r.r.l.l.r.l.l.r.r.ok :=
  Work.join start.l.l.l.l.l.l.l.l.l.l.r.r.r.r.r.r.r.r.l.l.r.l.l.r.r (by decide +kernel) part_llllllllllrrrrrrrrllrllrrl part_llllllllllrrrrrrrrllrllrrr

theorem part_llllllllllrrrrrrrrllrllr : start.l.l.l.l.l.l.l.l.l.l.r.r.r.r.r.r.r.r.l.l.r.l.l.r.ok :=
  Work.join start.l.l.l.l.l.l.l.l.l.l.r.r.r.r.r.r.r.r.l.l.r.l.l.r (by decide +kernel) part_llllllllllrrrrrrrrllrllrl part_llllllllllrrrrrrrrllrllrr

theorem part_llllllllllrrrrrrrrllrll : start.l.l.l.l.l.l.l.l.l.l.r.r.r.r.r.r.r.r.l.l.r.l.l.ok :=
  Work.join start.l.l.l.l.l.l.l.l.l.l.r.r.r.r.r.r.r.r.l.l.r.l.l (by decide +kernel) part_llllllllllrrrrrrrrllrlll part_llllllllllrrrrrrrrllrllr

theorem part_llllllllllrrrrrrrrllrlrl : start.l.l.l.l.l.l.l.l.l.l.r.r.r.r.r.r.r.r.l.l.r.l.r.l.ok := by
  apply Work.checked _ 0x1d35b23634d7272d986e86ce0da71b330e5b31ad38d9c5b389b074e5b3074e8d86cce56a70d69b1b38b64d835c9b336983a6b46e81ba38e4dad1c6ce0372d1b66866b4d66cc36d0dc1ad3711b36366365b26c6cb64d8366c6ce1ad358d5a6c0dad1ad9ac0d9b1b386acd8d969b06cd6356c6cd81ad68dad0356cb46ad99b21b86ad5a356b350dc03599ab5a360
  decide +kernel

theorem part_llllllllllrrrrrrrrllrlrrl : start.l.l.l.l.l.l.l.l.l.l.r.r.r.r.r.r.r.r.l.l.r.l.r.r.l.ok := by
  apply Work.checked _ 0x74cf898
  decide +kernel

theorem part_llllllllllrrrrrrrrllrlrrrl : start.l.l.l.l.l.l.l.l.l.l.r.r.r.r.r.r.r.r.l.l.r.l.r.r.r.l.ok := by
  apply Work.checked _ 0x6cce761b0d9cd836c74d86b58d69b307370356ac6ad9986cce6c68d5b2d0d9cd86d680da6cd87636c1b3718d9b360d9b1cd681cdb436b1b35c81acd66a366a6cd4365a72d8e5a1b38e6635a7336036d1cdad01ccd3568db1b869b3633c4371b1ab46ce68e70d9a6c6cd8c0da7361cc6ce6366c371c1b36339c4d69b1b361b36306d370dac6cda0d59acc6b4d63669cc00
  decide +kernel

theorem part_llllllllllrrrrrrrrllrlrrrr : start.l.l.l.l.l.l.l.l.l.l.r.r.r.r.r.r.r.r.l.l.r.l.r.r.r.r.ok := by
  apply Work.checked _ 0x6d3674f20dc36793a1ae5c91b8d98da6d986ccd63606d399b380db1c74d6c38dae4703c99b64f21ad9c36cc3666d370dc1cb5a701b5e4c1b670db30d96d368d872d71c0da71b4e19ad8da35b1b439720d6b61ae66c1ce36366c365b306cd366730d9c6cd8d8366c7361b38d9b06ce366c035a7933c91cb65a363716cb646e501d35b1d0e35e4c793a396cc6e41ba1ae4d99b530dd00
  decide +kernel

theorem part_llllllllllrrrrrrrrllrlrrr : start.l.l.l.l.l.l.l.l.l.l.r.r.r.r.r.r.r.r.l.l.r.l.r.r.r.ok :=
  Work.join start.l.l.l.l.l.l.l.l.l.l.r.r.r.r.r.r.r.r.l.l.r.l.r.r.r (by decide +kernel) part_llllllllllrrrrrrrrllrlrrrl part_llllllllllrrrrrrrrllrlrrrr

theorem part_llllllllllrrrrrrrrllrlrr : start.l.l.l.l.l.l.l.l.l.l.r.r.r.r.r.r.r.r.l.l.r.l.r.r.ok :=
  Work.join start.l.l.l.l.l.l.l.l.l.l.r.r.r.r.r.r.r.r.l.l.r.l.r.r (by decide +kernel) part_llllllllllrrrrrrrrllrlrrl part_llllllllllrrrrrrrrllrlrrr

theorem part_llllllllllrrrrrrrrllrlr : start.l.l.l.l.l.l.l.l.l.l.r.r.r.r.r.r.r.r.l.l.r.l.r.ok :=
  Work.join start.l.l.l.l.l.l.l.l.l.l.r.r.r.r.r.r.r.r.l.l.r.l.r (by decide +kernel) part_llllllllllrrrrrrrrllrlrl part_llllllllllrrrrrrrrllrlrr

theorem part_llllllllllrrrrrrrrllrl : start.l.l.l.l.l.l.l.l.l.l.r.r.r.r.r.r.r.r.l.l.r.l.ok :=
  Work.join start.l.l.l.l.l.l.l.l.l.l.r.r.r.r.r.r.r.r.l.l.r.l (by decide +kernel) part_llllllllllrrrrrrrrllrll part_llllllllllrrrrrrrrllrlr

theorem part_llllllllllrrrrrrrrllrrlllll : start.l.l.l.l.l.l.l.l.l.l.r.r.r.r.r.r.r.r.l.l.r.r.l.l.l.l.l.ok := by
  apply Work.checked _ 0x6ccd5a9c356a71b34d9a360d726b6435c9cb6618d99ab531ab53365a9b06b64d96c86b535b23740
  decide +kernel

theorem part_llllllllllrrrrrrrrllrrllllrll : start.l.l.l.l.l.l.l.l.l.l.r.r.r.r.r.r.r.r.l.l.r.r.l.l.l.l.r.l.l.ok := by
  apply Work.checked _ 0x6cb64d8d9726c3a671ccc6ac738cdc635a0da99ab5361ab536365b26c0
  decide +kernel

theorem part_llllllllllrrrrrrrrllrrllllrlrl : start.l.l.l.l.l.l.l.l.l.l.r.r.r.r.r.r.r.r.l.l.r.r.l.l.l.l.r.l.r.l.ok := by
  apply Work.checked _ 0x1ae4e5b23a8d8d6c9b2d91b5a1b0d5a8d96c9b33661d35a1e8c6cb64d99b30da6b43d186ad43696cc732d936365a6c1b2d9366c6ad3074d68c6ad4d56a365a9b2d90e9b470738b646ad4cd5a9a3659a6cb360d96c9b2d3359835a6cb647a0d5a9ab51ad51ad35a8c399a6b40
  decide +kernel

theorem part_llllllllllrrrrrrrrllrrllllrlrr : start.l.l.l.l.l.l.l.l.l.l.r.r.r.r.r.r.r.r.l.l.r.r.l.l.l.l.r.l.r.r.ok := by
  apply Work.checked _ 0x1ad36366c365b26c72e4d83666cc6ad4cd5a9b035b2d1ad68359b1ac72d3636686ccd98d599ab4d06b5635ad036b4669b5a3343599b363586ccd98e5a6c6b36074dad06b64d99a6b3635a0dd41b58e363a71b036ac6d686c74eb4361ab51ba8cf18d686cb58d99b30d69ab50e98d5669cc365a8d6a6ad356b06e1b4e1b2d06cb64d8d9a6c9b0d9c69b346c6b4d68cd8d6c3606ccd98d699b360d96c9b2d981b38cd6359a36669ad0d59a6acd1ab50d99a6b33586ad9356c81ad9365b236b43635a666c1cb4d63668dd1c69cb46b360e666cc6c72e4d86b3568e36366c35636c71ce1ab03666cd346cb53666cc0d696b49b334d68d69a86d3566ccd60365a6ccd986b4d6a1cc6ad3a4d80
  decide +kernel

theorem part_llllllllllrrrrrrrrllrrllllrlr : start.l.l.l.l.l.l.l.l.l.l.r.r.r.r.r.r.r.r.l.l.r.r.l.l.l.l.r.l.r.ok :=
  Work.join start.l.l.l.l.l.l.l.l.l.l.r.r.r.r.r.r.r.r.l.l.r.r.l.l.l.l.r.l.r (by decide +kernel) part_llllllllllrrrrrrrrllrrllllrlrl part_llllllllllrrrrrrrrllrrllllrlrr

theorem part_llllllllllrrrrrrrrllrrllllrl : start.l.l.l.l.l.l.l.l.l.l.r.r.r.r.r.r.r.r.l.l.r.r.l.l.l.l.r.l.ok :=
  Work.join start.l.l.l.l.l.l.l.l.l.l.r.r.r.r.r.r.r.r.l.l.r.r.l.l.l.l.r.l (by decide +kernel) part_llllllllllrrrrrrrrllrrllllrll part_llllllllllrrrrrrrrllrrllllrlr

theorem part_llllllllllrrrrrrrrllrrllllrrl : start.l.l.l.l.l.l.l.l.l.l.r.r.r.r.r.r.r.r.l.l.r.r.l.l.l.l.r.r.l.ok := by
  apply Work.checked _ 0x6ad936365b26c3d19a758cd1b51d3c3639d1b0d5b20d96d4c6d4cd5b26c0
  decide +kernel

theorem part_llllllllllrrrrrrrrllrrllllrrrl : start.l.l.l.l.l.l.l.l.l.l.r.r.r.r.r.r.r.r.l.l.r.r.l.l.l.l.r.r.r.l.ok := by
  apply Work.checked _ 0x6adae471a358ee4669ae4d96cc3d0e61b50f46672d936a66ad930e9b90f461ad91ad98e99ad4e0e3ae4636a66ad4d86ad936399a6cd1b06b93a99ad306b4e5b238357a3340
  decide +kernel

theorem part_llllllllllrrrrrrrrllrrllllrrrrll : start.l.l.l.l.l.l.l.l.l.l.r.r.r.r.r.r.r.r.l.l.r.r.l.l.l.l.r.r.r.r.l.l.ok := by
  apply Work.checked _ 0x1ce339c635a35a726b4366cd1b35a1b1acd99b0d969b336660d87333661b4cdb18e6ad61c365b20d5b26c6b366361e2d3a72d6471a36a36c669ab667239ad0d86ad903666cc6b36366c1cb64d99b380dc66e31ad1cb4d86b5935a6ccd60d8e6ad661c3666c8dd1c7272e41ccce6636365b26c35a6cb646d686c6b4d96c8eb4361ab51ab65a36b43635a9b5a1b0d96a06ccd4d9b1b343666cc6ccd9a0365b31b3359b074d6c875a31b2d98d99b30d69ab643a60
  decide +kernel

theorem part_llllllllllrrrrrrrrllrrllllrrrrlr : start.l.l.l.l.l.l.l.l.l.l.r.r.r.r.r.r.r.r.l.l.r.r.l.l.l.l.r.r.r.r.l.r.ok := by
  apply Work.checked _ 0x6af4668d8f19a758e346d439b4669ae4d96d30ed0d86d46b4e99d8e0f4398d99b26b38d9b06b9396cc1cc3573303a5b531d4cd7a33470396cc6ccd69c1d35c8372d1c69b65a36b4361ab51d4eb0e3a9d470d5a86ccd98d5a99ad360d7272d90eb18d99b31ad335a61ad9365b21d4c365b23666a6cd8d9a1b2d93666cc1ce1ab3669a365b26ccd9839c1cccd981ab538d973346c3996e8e346c74d6c8cd35a6b51c6c356a06ccd98d69b1ad360d726cb6603a72d91c69ad9365b30e9d0e60
  decide +kernel

theorem part_llllllllllrrrrrrrrllrrllllrrrrl : start.l.l.l.l.l.l.l.l.l.l.r.r.r.r.r.r.r.r.l.l.r.r.l.l.l.l.r.r.r.r.l.ok :=
  Work.join start.l.l.l.l.l.l.l.l.l.l.r.r.r.r.r.r.r.r.l.l.r.r.l.l.l.l.r.r.r.r.l (by decide +kernel) part_llllllllllrrrrrrrrllrrllllrrrrll part_llllllllllrrrrrrrrllrrllllrrrrlr

theorem part_llllllllllrrrrrrrrllrrllllrrrrr : start.l.l.l.l.l.l.l.l.l.l.r.r.r.r.r.r.r.r.l.l.r.r.l.l.l.l.r.r.r.r.r.ok := by
  apply Work.checked _ 0x6cb6636a71ab64d83a6b90eb46369c6cd86cb64d8d96c9b072d93666d4e06b65a3d0365b5a3343671b31ad363669b072d93666cd381b5a3d06ccd635a6c6cd83666cc6b93635a6c0eb1b5a06d68cd36b4786c0
  decide +kernel

theorem part_llllllllllrrrrrrrrllrrllllrrrr : start.l.l.l.l.l.l.l.l.l.l.r.r.r.r.r.r.r.r.l.l.r.r.l.l.l.l.r.r.r.r.ok :=
  Work.join start.l.l.l.l.l.l.l.l.l.l.r.r.r.r.r.r.r.r.l.l.r.r.l.l.l.l.r.r.r.r (by decide +kernel) part_llllllllllrrrrrrrrllrrllllrrrrl part_llllllllllrrrrrrrrllrrllllrrrrr

theorem part_llllllllllrrrrrrrrllrrllllrrr : start.l.l.l.l.l.l.l.l.l.l.r.r.r.r.r.r.r.r.l.l.r.r.l.l.l.l.r.r.r.ok :=
  Work.join start.l.l.l.l.l.l.l.l.l.l.r.r.r.r.r.r.r.r.l.l.r.r.l.l.l.l.r.r.r (by decide +kernel) part_llllllllllrrrrrrrrllrrllllrrrl part_llllllllllrrrrrrrrllrrllllrrrr

theorem part_llllllllllrrrrrrrrllrrllllrr : start.l.l.l.l.l.l.l.l.l.l.r.r.r.r.r.r.r.r.l.l.r.r.l.l.l.l.r.r.ok :=
  Work.join start.l.l.l.l.l.l.l.l.l.l.r.r.r.r.r.r.r.r.l.l.r.r.l.l.l.l.r.r (by decide +kernel) part_llllllllllrrrrrrrrllrrllllrrl part_llllllllllrrrrrrrrllrrllllrrr

theorem part_llllllllllrrrrrrrrllrrllllr : start.l.l.l.l.l.l.l.l.l.l.r.r.r.r.r.r.r.r.l.l.r.r.l.l.l.l.r.ok :=
  Work.join start.l.l.l.l.l.l.l.l.l.l.r.r.r.r.r.r.r.r.l.l.r.r.l.l.l.l.r (by decide +kernel) part_llllllllllrrrrrrrrllrrllllrl part_llllllllllrrrrrrrrllrrllllrr

theorem part_llllllllllrrrrrrrrllrrllll : start.l.l.l.l.l.l.l.l.l.l.r.r.r.r.r.r.r.r.l.l.r.r.l.l.l.l.ok :=
  Work.join start.l.l.l.l.l.l.l.l.l.l.r.r.r.r.r.r.r.r.l.l.r.r.l.l.l.l (by decide +kernel) part_llllllllllrrrrrrrrllrrlllll part_llllllllllrrrrrrrrllrrllllr

theorem part_llllllllllrrrrrrrrllrrlllr : start.l.l.l.l.l.l.l.l.l.l.r.r.r.r.r.r.r.r.l.l.r.r.l.l.l.r.ok := by
  apply Work.checked _ 0x1ab6636365b26d0dae4669ad3666c8f4361ab51b5a3d0d8dac6e5a1b0d5b20e5b531ad4e3573346c0e5b386d38d9b074d720e719ce31ad1b2e4d61ad3666c8d69cb6436356ccd1ad365b21b0d99b236a6d9686c6d6ac386cb641ab538d5b26c3d19a6d68cd1b1b5a334dad19b0d81b38d9b0d9b1b360e5b31b3366035c9cb661c7a31b2d93666cc39ad0e6b460
  decide +kernel

theorem part_llllllllllrrrrrrrrllrrlll : start.l.l.l.l.l.l.l.l.l.l.r.r.r.r.r.r.r.r.l.l.r.r.l.l.l.ok :=
  Work.join start.l.l.l.l.l.l.l.l.l.l.r.r.r.r.r.r.r.r.l.l.r.r.l.l.l (by decide +kernel) part_llllllllllrrrrrrrrllrrllll part_llllllllllrrrrrrrrllrrlllr

theorem part_llllllllllrrrrrrrrllrrllrl : start.l.l.l.l.l.l.l.l.l.l.r.r.r.r.r.r.r.r.l.l.r.r.l.l.r.l.ok := by
  apply Work.checked _ 0x78e336639b61c6e3873360f1b8736c1b1b8e31cd68da6cd839e0db1b35a1b60e6d61c6e380
  decide +kernel

theorem part_llllllllllrrrrrrrrllrrllrrll : start.l.l.l.l.l.l.l.l.l.l.r.r.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.ok := by
  apply Work.checked _ 0x1b363635b18d96a36b19ad93686b61b36a63686cd8cd6c60e59cb1ad38e4da6720d9b19b3631b1ad936a3743670da746e86cd83657286b336635a3a6746b1ae346b33540d9b1ad361b36366c1b3359b0d9b1acd80e969ac6b638e9369686cd359b06b6335a4d8e99b1ac6b631ab0d66b1b334d681ad366c36c3666cc6b4d9b00
  decide +kernel

theorem part_llllllllllrrrrrrrrllrrllrrlrl : start.l.l.l.l.l.l.l.l.l.l.r.r.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.r.l.ok := by
  apply Work.checked _ 0x1d3393a668d6d89d1cc6b698e8e9836c6d60d6b19b363a59b0dac1ada61cb66b470da1b4cd6c9d0d6c35b4c741b363966b0dc35c99d274b46b5ad18e8e9c35cc71d21b363966b03699acd9b0da0d96b4d68d86b6b18359b3471b335698d66cd0733a706ad66a635cc07334e668ec71b1ae336035a6cd86d874b4d635cc71d26cb90d9a6cd80
  decide +kernel

theorem part_llllllllllrrrrrrrrllrrllrrlrrl : start.l.l.l.l.l.l.l.l.l.l.r.r.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.r.r.l.ok := by
  apply Work.checked _ 0x74b358d69c749b4ce435a6cd835b19ad89ad1d33a7435b0e674e1b0d9b19ad886b358d99a6b340
  decide +kernel

theorem part_llllllllllrrrrrrrrllrrllrrlrrrll : start.l.l.l.l.l.l.l.l.l.l.r.r.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.r.r.r.l.l.ok := by
  apply Work.checked _ 0x1ae6d0d70dc70e5d1b1ae30e5ad8e672d072d6b41ada6d835c1ad68b666b360d74396b5a1ac0
  decide +kernel

theorem part_llllllllllrrrrrrrrllrrllrrlrrrlrll : start.l.l.l.l.l.l.l.l.l.l.r.r.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.r.r.r.l.r.l.l.ok := by
  apply Work.checked _ 0x6b3635a5ad26c366c72d360d99ab59361b36365b26c0da9d1d3a0d9b1cb4d86cd9a1b3365a9b0d9a6b4d81d33a740
  decide +kernel

theorem part_llllllllllrrrrrrrrllrrllrrlrrrlrlr : start.l.l.l.l.l.l.l.l.l.l.r.r.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.r.r.r.l.r.l.r.ok := by
  apply Work.checked _ 0x1cb7270da35d31d0d6c5b48e6c5b36396a6c3706ba61cb59b361c35cc1d33a9d0d68d74c70366b1d38e99c835c9d1d3a1ad86d938d6c9d0d686ce2d9b11b3635a6c9b0f19ba360e5b93876336cd86c0e9d1d3a0d9b1b2e4d86b36686ce365b26c3666b4d81d38e9d03a746e86b1d3a3a743606b98e35cc70d96c8dc5b3a70dc1ad872d5b3470da1b398d8d6c60366c72d361b36686cd8d96c9b0d9a6b4d80e97274b1ada63a3698d7267486d35b074cdb27435a35b531d0d6c5ad23666b361b46cd8d96a6c3666b360733a61ad633666acd86d60d74c1d33a7436399d31b03a5a72c6b698e8da63699d206b3668e366c6cb4d86b36680
  decide +kernel

theorem part_llllllllllrrrrrrrrllrrllrrlrrrlrl : start.l.l.l.l.l.l.l.l.l.l.r.r.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.r.r.r.l.r.l.ok :=
  Work.join start.l.l.l.l.l.l.l.l.l.l.r.r.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.r.r.r.l.r.l (by decide +kernel) part_llllllllllrrrrrrrrllrrllrrlrrrlrll part_llllllllllrrrrrrrrllrrllrrlrrrlrlr

theorem part_llllllllllrrrrrrrrllrrllrrlrrrlrr : start.l.l.l.l.l.l.l.l.l.l.r.r.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.r.r.r.l.r.r.ok := by
  apply Work.checked _ 0x1acd8d69749ad0d9b60d69b1b362d9b135a1b36365c9b035b31c6b663a83669acd86d86b4d8d6c5b49ac3669acd81b4cd6c9d035b31ad61ae4d6cc1b361ad98e35b31b64366c0
  decide +kernel

theorem part_llllllllllrrrrrrrrllrrllrrlrrrlr : start.l.l.l.l.l.l.l.l.l.l.r.r.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.r.r.r.l.r.ok :=
  Work.join start.l.l.l.l.l.l.l.l.l.l.r.r.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.r.r.r.l.r (by decide +kernel) part_llllllllllrrrrrrrrllrrllrrlrrrlrl part_llllllllllrrrrrrrrllrrllrrlrrrlrr

theorem part_llllllllllrrrrrrrrllrrllrrlrrrl : start.l.l.l.l.l.l.l.l.l.l.r.r.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.r.r.r.l.ok :=
  Work.join start.l.l.l.l.l.l.l.l.l.l.r.r.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.r.r.r.l (by decide +kernel) part_llllllllllrrrrrrrrllrrllrrlrrrll part_llllllllllrrrrrrrrllrrllrrlrrrlr

theorem part_llllllllllrrrrrrrrllrrllrrlrrrr : start.l.l.l.l.l.l.l.l.l.l.r.r.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.r.r.r.r.ok := by
  apply Work.checked _ 0x1cb69ad8635cc35b631d0e66b66386b61ae63a0dc5d33963c9d1d3390dc1ccd66cd1c1cb69ad8635d306b3668e359b1d2d361b35a0e66d4c3a66b3668e1ae6035d2d1d33c9c74c0
  decide +kernel

theorem part_llllllllllrrrrrrrrllrrllrrlrrr : start.l.l.l.l.l.l.l.l.l.l.r.r.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.r.r.r.ok :=
  Work.join start.l.l.l.l.l.l.l.l.l.l.r.r.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.r.r.r (by decide +kernel) part_llllllllllrrrrrrrrllrrllrrlrrrl part_llllllllllrrrrrrrrllrrllrrlrrrr

theorem part_llllllllllrrrrrrrrllrrllrrlrr : start.l.l.l.l.l.l.l.l.l.l.r.r.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.r.r.ok :=
  Work.join start.l.l.l.l.l.l.l.l.l.l.r.r.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.r.r (by decide +kernel) part_llllllllllrrrrrrrrllrrllrrlrrl part_llllllllllrrrrrrrrllrrllrrlrrr

theorem part_llllllllllrrrrrrrrllrrllrrlr : start.l.l.l.l.l.l.l.l.l.l.r.r.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.r.ok :=
  Work.join start.l.l.l.l.l.l.l.l.l.l.r.r.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.r (by decide +kernel) part_llllllllllrrrrrrrrllrrllrrlrl part_llllllllllrrrrrrrrllrrllrrlrr

theorem part_llllllllllrrrrrrrrllrrllrrl : start.l.l.l.l.l.l.l.l.l.l.r.r.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.ok :=
  Work.join start.l.l.l.l.l.l.l.l.l.l.r.r.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l (by decide +kernel) part_llllllllllrrrrrrrrllrrllrrll part_llllllllllrrrrrrrrllrrllrrlr

theorem part_llllllllllrrrrrrrrllrrllrrr : start.l.l.l.l.l.l.l.l.l.l.r.r.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.ok := by
  apply Work.checked _ 0x1d2d3968dc9d1d31ad8e3a60da6d8366c66b631b2d91ad98e35b31b660d9b0db19ad98da1ad8366c66cd8c1ad358f19cc6ccd035b1b361b61b3635a6c35b1b360366c72cd61ba1b4ce935a35ad631d1ae4e1ad8ce98366c6b3581b63366c6b361b5a0366c6cb9361ad366c1b38d5b26c366c6b4d81b36635ac35b31ad981b34d66c36c366c6b4d86b4d9b035ac71ad98d6b00
  decide +kernel

theorem part_llllllllllrrrrrrrrllrrllrr : start.l.l.l.l.l.l.l.l.l.l.r.r.r.r.r.r.r.r.l.l.r.r.l.l.r.r.ok :=
  Work.join start.l.l.l.l.l.l.l.l.l.l.r.r.r.r.r.r.r.r.l.l.r.r.l.l.r.r (by decide +kernel) part_llllllllllrrrrrrrrllrrllrrl part_llllllllllrrrrrrrrllrrllrrr

theorem part_llllllllllrrrrrrrrllrrllr : start.l.l.l.l.l.l.l.l.l.l.r.r.r.r.r.r.r.r.l.l.r.r.l.l.r.ok :=
  Work.join start.l.l.l.l.l.l.l.l.l.l.r.r.r.r.r.r.r.r.l.l.r.r.l.l.r (by decide +kernel) part_llllllllllrrrrrrrrllrrllrl part_llllllllllrrrrrrrrllrrllrr

theorem part_llllllllllrrrrrrrrllrrll : start.l.l.l.l.l.l.l.l.l.l.r.r.r.r.r.r.r.r.l.l.r.r.l.l.ok :=
  Work.join start.l.l.l.l.l.l.l.l.l.l.r.r.r.r.r.r.r.r.l.l.r.r.l.l (by decide +kernel) part_llllllllllrrrrrrrrllrrlll part_llllllllllrrrrrrrrllrrllr

theorem part_llllllllllrrrrrrrrllrrlrlll : start.l.l.l.l.l.l.l.l.l.l.r.r.r.r.r.r.r.r.l.l.r.r.l.r.l.l.l.ok := by
  apply Work.checked _ 0x1ae6d19b0da8d99b358cd86ad439d19ad35b0e37461b946cd68e370d69ad874d686d30d99ccd035d274cdcb1c0d6c6d86b61acd35a1ad939b0d9b0e99ad0d9c721e334d98d68dad19b1b386cd8366d4c6d1b26b8d8e636681ad98e35b1c35cd8c7472dc368359ad19acd8c6cce35a358d69b46c80
  decide +kernel

theorem part_llllllllllrrrrrrrrllrrlrllrlll : start.l.l.l.l.l.l.l.l.l.l.r.r.r.r.r.r.r.r.l.l.r.r.l.r.l.l.r.l.l.l.ok := by
  apply Work.checked _ 0x1ba7436e0b5c6b46b51ad361b98da0da745acd5a8d6cc3a70399cc78f072d366721ab66370d726b3580d7337431d91cd8b56a6e0d6c1ae4cda6c358da6d1b86c1ae64ec8e9d174ce61ad98366c66b4d872d86ab5a6358d9b0d9a074cdb274396d4e81b363636636c71c8d9c6728d696c9b2d91b3638d3650da66cb6346b4cd991b3568d65ad301cb4d4e99b26ad0e9d0d56a9ae41b636b435c3563671b1a9b34d8d435a6c6ad5a1ccd8738c6cd68d8d935943c9c6b63872d8cd9c61d4e35b1b4365cc6c6ccd8d0395672a9cce34e5354d96a6a6ca83556aa9b2d6986d80
  decide +kernel

theorem part_llllllllllrrrrrrrrllrrlrllrllr : start.l.l.l.l.l.l.l.l.l.l.r.r.r.r.r.r.r.r.l.l.r.r.l.r.l.l.r.l.l.r.ok := by
  apply Work.checked _ 0x1b98dd382d99ad86b61ce31acb70d6c3666e072e98d74e039b45ab5359a8e7036731ce1ad4d96b306d38e9ad40db4c71ad98c6b5a46b5b18e8e5b361b435ce19b36306b93a67530738e34d94d56a8d9b1b86c9b8a6cad50d699acc6ad1b4ce5b1a3596a06d693c366d06b98cdb18d696b48d9b1a9b34d1cce63399cc60e5a7474cd98db16b48355aa6ab546d56a86ab36550da6d1b380
  decide +kernel

theorem part_llllllllllrrrrrrrrllrrlrllrll : start.l.l.l.l.l.l.l.l.l.l.r.r.r.r.r.r.r.r.l.l.r.r.l.r.l.l.r.l.l.ok :=
  Work.join start.l.l.l.l.l.l.l.l.l.l.r.r.r.r.r.r.r.r.l.l.r.r.l.r.l.l.r.l.l (by decide +kernel) part_llllllllllrrrrrrrrllrrlrllrlll part_llllllllllrrrrrrrrllrrlrllrllr

theorem part_llllllllllrrrrrrrrllrrlrllrlrlll : start.l.l.l.l.l.l.l.l.l.l.r.r.r.r.r.r.r.r.l.l.r.r.l.r.l.l.r.l.r.l.l.l.ok := by
  apply Work.checked _ 0x1cbad1c38dad1c736386e439749c6d638d9b18dc8359a69b1acd1d33661acb566a358d9a399b0d9ab61b46ccd81ace364e5a8dac66c6c6b26cd8d8d66035a6d1ab395a8d83599a9cb46ce2d61b2b536572c1aad535a37541ccd0
  decide +kernel

theorem part_llllllllllrrrrrrrrllrrlrllrlrllrl : start.l.l.l.l.l.l.l.l.l.l.r.r.r.r.r.r.r.r.l.l.r.r.l.r.l.l.r.l.r.l.l.r.l.ok := by
  apply Work.checked _ 0x1acad99a6a35a5b348d95aa6ab650d666ca6b4733634d94d50d9b0
  decide +kernel

theorem part_llllllllllrrrrrrrrllrrlrllrlrllrrl : start.l.l.l.l.l.l.l.l.l.l.r.r.r.r.r.r.r.r.l.l.r.r.l.r.l.l.r.l.r.l.l.r.r.l.ok := by
  apply Work.checked _ 0x6cb4d4d696a72d0d9cad436c71c9b29b2b546cb64cd950
  decide +kernel

theorem part_llllllllllrrrrrrrrllrrlrllrlrllrrrl : start.l.l.l.l.l.l.l.l.l.l.r.r.r.r.r.r.r.r.l.l.r.r.l.r.l.l.r.l.r.l.l.r.r.r.l.ok := by
  apply Work.checked _ 0x1ad8e35635ac746e30d69ae4355aa7334d4d99aa0d6a6c6d835a6c6ad986cd86b6360d696ad531aad691b361b361ad2d56a9d0d63668e668396c6d1ce361ab636365ac1ba6373074cd6ac741b3366a370d9b06ad936666b8d0d6c366b61b06cad4cd999ca6a8e5a99cb5935a0d9ab54366c70d99aab551b1b20
  decide +kernel

theorem part_llllllllllrrrrrrrrllrrlrllrlrllrrrr : start.l.l.l.l.l.l.l.l.l.l.r.r.r.r.r.r.r.r.l.l.r.r.l.r.l.l.r.l.r.l.l.r.r.r.r.ok := by
  apply Work.checked _ 0x735b0ec35a70d730d6a71ccc72e43666c6cc73363586cd8e6359835a71cc366b471b1ac35a73358e8d6706d686b536398d60d9c672c6b1b3636358f19c8e71686cd2d9b135a36697334c6b41aad368db461b4d8d9a1ab5639c5a66ccce58d58366b0da6c6cd03666a6d1cb31b36398d8da71b31b06b61b356a8d86b359a38d9a686b4cd4e5a39999cb0d56a6cae50d56a9aad9472ac3668d9a68d5a6b46ab53656a36c1ad1acd8d80
  decide +kernel

theorem part_llllllllllrrrrrrrrllrrlrllrlrllrrr : start.l.l.l.l.l.l.l.l.l.l.r.r.r.r.r.r.r.r.l.l.r.r.l.r.l.l.r.l.r.l.l.r.r.r.ok :=
  Work.join start.l.l.l.l.l.l.l.l.l.l.r.r.r.r.r.r.r.r.l.l.r.r.l.r.l.l.r.l.r.l.l.r.r.r (by decide +kernel) part_llllllllllrrrrrrrrllrrlrllrlrllrrrl part_llllllllllrrrrrrrrllrrlrllrlrllrrrr

theorem part_llllllllllrrrrrrrrllrrlrllrlrllrr : start.l.l.l.l.l.l.l.l.l.l.r.r.r.r.r.r.r.r.l.l.r.r.l.r.l.l.r.l.r.l.l.r.r.ok :=
  Work.join start.l.l.l.l.l.l.l.l.l.l.r.r.r.r.r.r.r.r.l.l.r.r.l.r.l.l.r.l.r.l.l.r.r (by decide +kernel) part_llllllllllrrrrrrrrllrrlrllrlrllrrl part_llllllllllrrrrrrrrllrrlrllrlrllrrr

theorem part_llllllllllrrrrrrrrllrrlrllrlrllr : start.l.l.l.l.l.l.l.l.l.l.r.r.r.r.r.r.r.r.l.l.r.r.l.r.l.l.r.l.r.l.l.r.ok :=
  Work.join start.l.l.l.l.l.l.l.l.l.l.r.r.r.r.r.r.r.r.l.l.r.r.l.r.l.l.r.l.r.l.l.r (by decide +kernel) part_llllllllllrrrrrrrrllrrlrllrlrllrl part_llllllllllrrrrrrrrllrrlrllrlrllrr

theorem part_llllllllllrrrrrrrrllrrlrllrlrll : start.l.l.l.l.l.l.l.l.l.l.r.r.r.r.r.r.r.r.l.l.r.r.l.r.l.l.r.l.r.l.l.ok :=
  Work.join start.l.l.l.l.l.l.l.l.l.l.r.r.r.r.r.r.r.r.l.l.r.r.l.r.l.l.r.l.r.l.l (by decide +kernel) part_llllllllllrrrrrrrrllrrlrllrlrlll part_llllllllllrrrrrrrrllrrlrllrlrllr

theorem part_llllllllllrrrrrrrrllrrlrllrlrlr : start.l.l.l.l.l.l.l.l.l.l.r.r.r.r.r.r.r.r.l.l.r.r.l.r.l.l.r.l.r.l.r.ok := by
  apply Work.checked _ 0x763670d8db31b0ed46b6c1cc7356c360d99a72d938d983999a6ce39c346d38d8d69d1b306acd72a6b40e5c9b391b46b36368d740
  decide +kernel

theorem part_llllllllllrrrrrrrrllrrlrllrlrl : start.l.l.l.l.l.l.l.l.l.l.r.r.r.r.r.r.r.r.l.l.r.r.l.r.l.l.r.l.r.l.ok :=
  Work.join start.l.l.l.l.l.l.l.l.l.l.r.r.r.r.r.r.r.r.l.l.r.r.l.r.l.l.r.l.r.l (by decide +kernel) part_llllllllllrrrrrrrrllrrlrllrlrll part_llllllllllrrrrrrrrllrrlrllrlrlr

theorem part_llllllllllrrrrrrrrllrrlrllrlrrll : start.l.l.l.l.l.l.l.l.l.l.r.r.r.r.r.r.r.r.l.l.r.r.l.r.l.l.r.l.r.r.l.l.ok := by
  apply Work.checked _ 0x1b9c3399a63975a3871d8e3c70d83674d9ac1ae61b8dc1cce70cd9c6c1ad4db0d66b0e66b0f1c6ce0da6c6cd86cd873636c36700e5a72d1d335368dc666b0e569b4b539680e65a69ccd8cd6365a1ad2d56a9d06b368d60
  decide +kernel

theorem part_llllllllllrrrrrrrrllrrlrllrlrrlr : start.l.l.l.l.l.l.l.l.l.l.r.r.r.r.r.r.r.r.l.l.r.r.l.r.l.l.r.l.r.r.l.r.ok := by
  apply Work.checked _ 0x1b8cdc6c6c3669d8ce60d672d1cb4cd666c6b40da6c6d360dad61e5b21b3639b0366c6cd86cd8736370d9c0e71ad1b46e3b0d9c8dcc1ad63636c70d9b31ac6b98d81d2d64d72d2355a6ab947355a81acb5a6368d66c1d3666e370e0db4b64356b1b46cd81aae65a4d56b48d6a9aad690d99b30da6b591cda1ce360359ad1c6b4b5a636a86b61b58e365b31b0d9cc1ccd98cd99b31874cd8da71b4c39b4366a9aae59a0d99b835a74cd86cd61b63361b38d60da6c6d361ad1ba4d8da6c35a0366ce1b1b34c762d91cd8e3670e5a1b363364e5b2366c71b31cb906cd34d4d9a69a8d99ac66ccd8c35c56b29b334d4d999a80d696b49ad1b363399b18d686b4b5aa61aad4da36b4360
  decide +kernel

theorem part_llllllllllrrrrrrrrllrrlrllrlrrl : start.l.l.l.l.l.l.l.l.l.l.r.r.r.r.r.r.r.r.l.l.r.r.l.r.l.l.r.l.r.r.l.ok :=
  Work.join start.l.l.l.l.l.l.l.l.l.l.r.r.r.r.r.r.r.r.l.l.r.r.l.r.l.l.r.l.r.r.l (by decide +kernel) part_llllllllllrrrrrrrrllrrlrllrlrrll part_llllllllllrrrrrrrrllrrlrllrlrrlr

theorem part_llllllllllrrrrrrrrllrrlrllrlrrr : start.l.l.l.l.l.l.l.l.l.l.r.r.r.r.r.r.r.r.l.l.r.r.l.r.l.l.r.l.r.r.r.ok := by
  apply Work.checked _ 0x1d9ac366b30de0eb1b361b83b1b61d3a1dad0d6c360e99b31b472d386cd8e70d58da9c6cd86c0db1d1b63a1ad335a61b34e6686d56a3356a83972738e706d6687338d670d69b0d69a0
  decide +kernel

theorem part_llllllllllrrrrrrrrllrrlrllrlrr : start.l.l.l.l.l.l.l.l.l.l.r.r.r.r.r.r.r.r.l.l.r.r.l.r.l.l.r.l.r.r.ok :=
  Work.join start.l.l.l.l.l.l.l.l.l.l.r.r.r.r.r.r.r.r.l.l.r.r.l.r.l.l.r.l.r.r (by decide +kernel) part_llllllllllrrrrrrrrllrrlrllrlrrl part_llllllllllrrrrrrrrllrrlrllrlrrr

theorem part_llllllllllrrrrrrrrllrrlrllrlr : start.l.l.l.l.l.l.l.l.l.l.r.r.r.r.r.r.r.r.l.l.r.r.l.r.l.l.r.l.r.ok :=
  Work.join start.l.l.l.l.l.l.l.l.l.l.r.r.r.r.r.r.r.r.l.l.r.r.l.r.l.l.r.l.r (by decide +kernel) part_llllllllllrrrrrrrrllrrlrllrlrl part_llllllllllrrrrrrrrllrrlrllrlrr

theorem part_llllllllllrrrrrrrrllrrlrllrl : start.l.l.l.l.l.l.l.l.l.l.r.r.r.r.r.r.r.r.l.l.r.r.l.r.l.l.r.l.ok :=
  Work.join start.l.l.l.l.l.l.l.l.l.l.r.r.r.r.r.r.r.r.l.l.r.r.l.r.l.l.r.l (by decide +kernel) part_llllllllllrrrrrrrrllrrlrllrll part_llllllllllrrrrrrrrllrrlrllrlr

theorem part_llllllllllrrrrrrrrllrrlrllrrl : start.l.l.l.l.l.l.l.l.l.l.r.r.r.r.r.r.r.r.l.l.r.r.l.r.l.l.r.r.l.ok := by
  apply Work.checked _ 0x1e9b463a3c5d33a636a746b98da0dc1b6983af263a66d9b463a0e1db461d3748b5ccc746b69b0d6b072d9ac751b836b0dac66b3686b6681b4d793035b4cd69ad0f00
  decide +kernel

theorem part_llllllllllrrrrrrrrllrrlrllrrrll : start.l.l.l.l.l.l.l.l.l.l.r.r.r.r.r.r.r.r.l.l.r.r.l.r.l.l.r.r.r.l.l.ok := by
  apply Work.checked _ 0x1b637383c760d6b6635b306cd6cc6b581f0dd3a03a74763a1dac63c8f386e6035c9ace71b07396c9b5073398e9b3586e0733b1d072da6371b1b86cda366a35b80d726d8cd698e599d38d8d80d6cc751b35a3872d3669b0d6a6b35a03b471b5a8db301acd9b0dad0d674cd86d686cd68e0d9a6d8cd0da6d1ab58d6b306d3399a0db19cc6b58d8db1d06b4e974c1b4ce63668d697326b34cd9c60d69a9ad355aa0733636667306ccf1c6c359b343969cb591ad35a366b50359ad1b61b338d8036c74763686b670db0d74e1ad606b4d74c1ae636c371b4366b31ad86ce35b0366c66cd8c6cd35a3535a6d1ad03a66c6e33586b5a4d696cd880
  decide +kernel

theorem part_llllllllllrrrrrrrrllrrlrllrrrlrl : start.l.l.l.l.l.l.l.l.l.l.r.r.r.r.r.r.r.r.l.l.r.r.l.r.l.l.r.r.r.l.r.l.ok := by
  apply Work.checked _ 0x6ba9c3a66d98e0e35b631d1ae636c1cb5a6c36a366b1ad06b363359ac6359ad19b34d68d681ae9399d30d749d2d6c40
  decide +kernel

theorem part_llllllllllrrrrrrrrllrrlrllrrrlrrll : start.l.l.l.l.l.l.l.l.l.l.r.r.r.r.r.r.r.r.l.l.r.r.l.r.l.l.r.r.r.l.r.r.l.l.ok := by
  apply Work.checked _ 0x72da6ba61d35d21b83728d69ae9866cd36c674c35a6b5a439b4706adb19a0e6d19d3369c3a66b64e83b16b49ab58e359b183726ba606b9b4673074cdb1c3a99ad638370d6c66d31ad8d8d1ad8b66c4d6699acd306b639730d69b2d503999ab5363980
  decide +kernel

theorem part_llllllllllrrrrrrrrllrrlrllrrrlrrlrll : start.l.l.l.l.l.l.l.l.l.l.r.r.r.r.r.r.r.r.l.l.r.r.l.r.l.l.r.r.r.l.r.r.l.r.l.l.ok := by
  apply Work.checked _ 0x1b398d9b239c73435a6dac361ad369c61e38d9c8366b46b1b35a3586b8da66c35b2399ccd86cd40e673871d8cda70e1b4e3670d68d74c6c6cd872e606cd668d6c39c6b60d669a9b3350d66b19b4da35874cd3663668d69b1b3403669d33986ad6c86b35a386b8d8d70d59ac3669b0d96a6ccd986b4d6c80
  decide +kernel

theorem part_llllllllllrrrrrrrrllrrlrllrrrlrrlrlr : start.l.l.l.l.l.l.l.l.l.l.r.r.r.r.r.r.r.r.l.l.r.r.l.r.l.l.r.r.r.l.r.r.l.r.l.r.ok := by
  apply Work.checked _ 0x6b69d0dcc37386d8399b319ce39c360e66cce9d1b0d6cc1ad9c1b35ad1ad0d6d8e06d4e36a6c35a36a6c6d4d86cd80d74c74b5a474cdcc743a5cb98c0d9b4c6b46b3568da86ce36706e368dad343666ce06ccd6358d9b0d99b0e71ac6d1b33606d3363a99a366c39749ae46cd835996cd8d631c6b531aacd86b361ab966335ca6366c35a6b01d336730d6c399acc6b60d6c66cd986b586cd8d9c0d66b19ad35a35a1b34e68d68d9a6cc6cd00d6c74ce986b4d6a86e31ad3635a68d966ac3969d3360d96c9b33661ad35a80
  decide +kernel

theorem part_llllllllllrrrrrrrrllrrlrllrrrlrrlrl : start.l.l.l.l.l.l.l.l.l.l.r.r.r.r.r.r.r.r.l.l.r.r.l.r.l.l.r.r.r.l.r.r.l.r.l.ok :=
  Work.join start.l.l.l.l.l.l.l.l.l.l.r.r.r.r.r.r.r.r.l.l.r.r.l.r.l.l.r.r.r.l.r.r.l.r.l (by decide +kernel) part_llllllllllrrrrrrrrllrrlrllrrrlrrlrll part_llllllllllrrrrrrrrllrrlrllrrrlrrlrlr

theorem part_llllllllllrrrrrrrrllrrlrllrrrlrrlrr : start.l.l.l.l.l.l.l.l.l.l.r.r.r.r.r.r.r.r.l.l.r.r.l.r.l.l.r.r.r.l.r.r.l.r.r.ok := by
  apply Work.checked _ 0x733635a36c7473a1ad8b66c43696b4e8366b46b586f0db06d38dac746d30e66cd0d9b5ac1b35a06cd8cd9c635a6b46b46b4da366c06b58e8db1d0d6cd1b586b69c36c0d696cd89b363366c60359ad1c6c74ce98db1c6d8e0d69ad0d69ad1c0e71b86d3636c1d8e398db1b1b63606e335ce18d57333436c74731ad9c36c371b81b2d366c66ce301ad633a6399b1b8e361ad35a1b5a380
  decide +kernel

theorem part_llllllllllrrrrrrrrllrrlrllrrrlrrlr : start.l.l.l.l.l.l.l.l.l.l.r.r.r.r.r.r.r.r.l.l.r.r.l.r.l.l.r.r.r.l.r.r.l.r.ok :=
  Work.join start.l.l.l.l.l.l.l.l.l.l.r.r.r.r.r.r.r.r.l.l.r.r.l.r.l.l.r.r.r.l.r.r.l.r (by decide +kernel) part_llllllllllrrrrrrrrllrrlrllrrrlrrlrl part_llllllllllrrrrrrrrllrrlrllrrrlrrlrr

theorem part_llllllllllrrrrrrrrllrrlrllrrrlrrl : start.l.l.l.l.l.l.l.l.l.l.r.r.r.r.r.r.r.r.l.l.r.r.l.r.l.l.r.r.r.l.r.r.l.ok :=
  Work.join start.l.l.l.l.l.l.l.l.l.l.r.r.r.r.r.r.r.r.l.l.r.r.l.r.l.l.r.r.r.l.r.r.l (by decide +kernel) part_llllllllllrrrrrrrrllrrlrllrrrlrrll part_llllllllllrrrrrrrrllrrlrllrrrlrrlr

theorem part_llllllllllrrrrrrrrllrrlrllrrrlrrr : start.l.l.l.l.l.l.l.l.l.l.r.r.r.r.r.r.r.r.l.l.r.r.l.r.l.l.r.r.r.l.r.r.r.ok := by
  apply Work.checked _ 0x6d9ad18f8c35b63c1b6b1835d33a63c99b98e83c1b69b918733669d8ec39c1ad3a5cc0d6b4e99cc39d00dd26f260
  decide +kernel

theorem part_llllllllllrrrrrrrrllrrlrllrrrlrr : start.l.l.l.l.l.l.l.l.l.l.r.r.r.r.r.r.r.r.l.l.r.r.l.r.l.l.r.r.r.l.r.r.ok :=
  Work.join start.l.l.l.l.l.l.l.l.l.l.r.r.r.r.r.r.r.r.l.l.r.r.l.r.l.l.r.r.r.l.r.r (by decide +kernel) part_llllllllllrrrrrrrrllrrlrllrrrlrrl part_llllllllllrrrrrrrrllrrlrllrrrlrrr

theorem part_llllllllllrrrrrrrrllrrlrllrrrlr : start.l.l.l.l.l.l.l.l.l.l.r.r.r.r.r.r.r.r.l.l.r.r.l.r.l.l.r.r.r.l.r.ok :=
  Work.join start.l.l.l.l.l.l.l.l.l.l.r.r.r.r.r.r.r.r.l.l.r.r.l.r.l.l.r.r.r.l.r (by decide +kernel) part_llllllllllrrrrrrrrllrrlrllrrrlrl part_llllllllllrrrrrrrrllrrlrllrrrlrr

theorem part_llllllllllrrrrrrrrllrrlrllrrrl : start.l.l.l.l.l.l.l.l.l.l.r.r.r.r.r.r.r.r.l.l.r.r.l.r.l.l.r.r.r.l.ok :=
  Work.join start.l.l.l.l.l.l.l.l.l.l.r.r.r.r.r.r.r.r.l.l.r.r.l.r.l.l.r.r.r.l (by decide +kernel) part_llllllllllrrrrrrrrllrrlrllrrrll part_llllllllllrrrrrrrrllrrlrllrrrlr

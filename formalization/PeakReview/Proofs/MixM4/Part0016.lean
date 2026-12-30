module

public import PeakReview.Proofs.MixM4.Part0015

/-! Mixed root 4, leaves 312677 through 332521 of the proposed subdivision.
The unsigned trace checks both children even if an earlier guard could have closed their parent. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Fast.M4

set_option maxHeartbeats 40000000
set_option maxRecDepth 32768

theorem part_lllrrrlrlllrlrrrl : start.l.l.l.r.r.r.l.r.l.l.l.r.l.r.r.r.l.ok := by
  apply Work.checked _ 0x6b66b0d9b35b0369b1b272d0ea766b06b358d68d8b5a66c835b1c6cd6c1b63686ccd8d9b07566d0db19ad0d99b26b9c0356a6c6ab54d61b2d935a3569ad04d9b1cc6b3986d9b0d6a6a1cccd99a35a669b3636701accd5a9b0d69b1b2d4d82399cc5ccb992738d8d635a369b469b38d1cce41ba16b2e56c4da69ace3960dd08e71b3668d359a1cce61d9a3ac356cd61d9ac0ec7606cd8b9b135a35a6b4356a6b46ad506cd986d98d69a366c3597986b66c1cc3996c9ac6b4d686ad358d5a836c1ccce64b669366b61a9acd6351cb3986b4d66b0369ad0e3997325ad26ccd36399b0d66c6ce606d35b21c0
  decide +kernel

theorem part_lllrrrlrlllrlrrrr : start.l.l.l.r.r.r.l.r.l.l.l.r.l.r.r.r.r.ok := by
  apply Work.checked _ 0x1b362d9b12d96c93a6c71b3273366c1b5a3936c686b34d4d6a36c6c9b58d90365ad26b4b65b260d8d9a5aa66cb4c6ccb66c359a359b364d641b2d6936672d3070e717388e65d1da3c3668ed87a1ce06b4b64d69b1ad3681b33c366b46cd835a66cc6b4d8d69ad01ce39c1b638d0
  decide +kernel

theorem part_lllrrrlrlllrlrrr : start.l.l.l.r.r.r.l.r.l.l.l.r.l.r.r.r.ok :=
  Work.join start.l.l.l.r.r.r.l.r.l.l.l.r.l.r.r.r (by decide +kernel) part_lllrrrlrlllrlrrrl part_lllrrrlrlllrlrrrr

theorem part_lllrrrlrlllrlrr : start.l.l.l.r.r.r.l.r.l.l.l.r.l.r.r.ok :=
  Work.join start.l.l.l.r.r.r.l.r.l.l.l.r.l.r.r (by decide +kernel) part_lllrrrlrlllrlrrl part_lllrrrlrlllrlrrr

theorem part_lllrrrlrlllrlr : start.l.l.l.r.r.r.l.r.l.l.l.r.l.r.ok :=
  Work.join start.l.l.l.r.r.r.l.r.l.l.l.r.l.r (by decide +kernel) part_lllrrrlrlllrlrl part_lllrrrlrlllrlrr

theorem part_lllrrrlrlllrl : start.l.l.l.r.r.r.l.r.l.l.l.r.l.ok :=
  Work.join start.l.l.l.r.r.r.l.r.l.l.l.r.l (by decide +kernel) part_lllrrrlrlllrll part_lllrrrlrlllrlr

theorem part_lllrrrlrlllrr : start.l.l.l.r.r.r.l.r.l.l.l.r.r.ok := by
  apply Work.checked _ 0x6ccb59cc4d69b38d360dd1366ccc6d686c8e5728dc726c5b68d8b66c89cb63670d66369c7361ad86d8d3581ad9365b216d38d8cd65b4e18d96cc6d38d8db035b26cb64272b9435a733361b5a1cda86d8e361ad936b0cd9c61b36398d730e5b1b361ccd383999ccc6da36398d67380d96b49b2d969b04d5a9b4e34db06cd5b306ad94d56ca0d65cb49b33566c1c9ab64dac3903635a9b45b4e272d46b39998d6b50dd0b5b26b3513996ca1ad4da8e98d5b2356b49b34d916ad6936a1b4e34d941b0dd16c8
  decide +kernel

theorem part_lllrrrlrlllr : start.l.l.l.r.r.r.l.r.l.l.l.r.ok :=
  Work.join start.l.l.l.r.r.r.l.r.l.l.l.r (by decide +kernel) part_lllrrrlrlllrl part_lllrrrlrlllrr

theorem part_lllrrrlrlll : start.l.l.l.r.r.r.l.r.l.l.l.ok :=
  Work.join start.l.l.l.r.r.r.l.r.l.l.l (by decide +kernel) part_lllrrrlrllll part_lllrrrlrlllr

theorem part_lllrrrlrllr : start.l.l.l.r.r.r.l.r.l.l.r.ok := by
  apply Work.checked _ 0x1ecbc47b98f1721177c508f94bcaf1c4e9ab982f11e95d4e210
  decide +kernel

theorem part_lllrrrlrll : start.l.l.l.r.r.r.l.r.l.l.ok :=
  Work.join start.l.l.l.r.r.r.l.r.l.l (by decide +kernel) part_lllrrrlrlll part_lllrrrlrllr

theorem part_lllrrrlrlrllll : start.l.l.l.r.r.r.l.r.l.r.l.l.l.l.ok := by
  apply Work.checked _ 0x6d2e4d5a99ad4e0b35a5ab526b4e356a6c14e5728d674cc59ad4b6a4d5b29ad1ab9636a0cc72bd14356a6b46b64b646b34d8d99a1a6b4d68d95aa6b435a6c6ccd98d60d1b35a2d9b2d911b63364b5a4d66a4d9b196ca735b0ce64c7334d3653566a8364d69a9ad35a858335a5ab526b363569b056cb5693669ad360a72a6cae52e56ca4d95b29ad1b2cd96356a0ccd5a972b949ab64d8d966ac6ad071395ca1acd6365a6b4366c6b4d834d9b1acd61b34d9b068d66b645ce88d95b29ab46b363366c4d968c72cd4d68d999a9ab506c9b33535a3995cca6ad4359b1ad3583646cb64d96b22b65b26ad91418
  decide +kernel

theorem part_lllrrrlrlrlllrll : start.l.l.l.r.r.r.l.r.l.r.l.l.l.r.l.l.ok := by
  apply Work.checked _ 0x1cb9396c8
  decide +kernel

theorem part_lllrrrlrlrlllrlrl : start.l.l.l.r.r.r.l.r.l.r.l.l.l.r.l.r.l.ok := by
  apply Work.checked _ 0x6d3358d64d5b361b8d983666a6d9b0ecd80db338791ad98d64365a9b16cb64d89ab535a359ac4365a6cd8d9b06acf31b360793365a1acd8b5a6c4d69ac6b4d680d99ce1cb61b3358734cd69ac355b360da6d1a6d38d06cd8d98d98d9b3872d3506cad993665b321b38e6358d69b361ccd358356b1b2cdc83656cc9b2b6640eb4747386a9ad363649d364d8d4d9b1726cb06b36cd8359ac6b46a6b8d8d439c6cacb99a683a71b2cd61d4e8d66c0d99cc6ccd13b31d1b3634da5a1cecc36669ac1b334d6369cc1b33663666cc20
  decide +kernel

theorem part_lllrrrlrlrlllrlrrl : start.l.l.l.r.r.r.l.r.l.r.l.l.l.r.l.r.r.l.ok := by
  apply Work.checked _ 0x738d746b34371b0ea71ce1b8e0d69b1b4e1acd63613b34751ace1ccdc1bb343570e706b4d68d69b4359ac6d08dc6a6cd98d46cb365a1b36359ab06ccd8d9cc39a69b360d66b1b86cd5d0d83599ab1b3606cb4d9686d86cd9c3535c6b1a8d966cd8c3669ab3560d96cd86b66c1b370d8d9b1b06b38d9cc66cd3035a5b1b2d83a0
  decide +kernel

theorem part_lllrrrlrlrlllrlrrr : start.l.l.l.r.r.r.l.r.l.r.l.l.l.r.l.r.r.r.ok := by
  apply Work.checked _ 0x6ad66ccc35b33366c0d6c6cd86ce86cd89b368d8d69ad039d9acc1b363c3668d99399b1b1aa0e71b631ad8e35a1b4cda6ccda0d5b3607998d9b0d5b361ad9cc0366c5b36272d91ad35a1b34b669365b23596cc9b32e64139d1ad8d6c1ad35b0e686e3366c396cd81d99ac39c6b4365a9ad9b01ad334dc74da1cd8d83599a766c366e01b362d9b1365b235a6b436696c9b2d46ccb664d96c82359b46cda1b26b636c3646cad946b4d68d8b5a6b46c4da6c65ce321b6370d9371c7383999b30db1b474d86b49b4da3646d368cb69b4681ae4d96d226d36364d99a3656c8d69b46c9b4d8d4738ae714399b1ac6ccd1b33535ce0e9c69ccd035b26cb5910
  decide +kernel

theorem part_lllrrrlrlrlllrlrr : start.l.l.l.r.r.r.l.r.l.r.l.l.l.r.l.r.r.ok :=
  Work.join start.l.l.l.r.r.r.l.r.l.r.l.l.l.r.l.r.r (by decide +kernel) part_lllrrrlrlrlllrlrrl part_lllrrrlrlrlllrlrrr

theorem part_lllrrrlrlrlllrlr : start.l.l.l.r.r.r.l.r.l.r.l.l.l.r.l.r.ok :=
  Work.join start.l.l.l.r.r.r.l.r.l.r.l.l.l.r.l.r (by decide +kernel) part_lllrrrlrlrlllrlrl part_lllrrrlrlrlllrlrr

theorem part_lllrrrlrlrlllrl : start.l.l.l.r.r.r.l.r.l.r.l.l.l.r.l.ok :=
  Work.join start.l.l.l.r.r.r.l.r.l.r.l.l.l.r.l (by decide +kernel) part_lllrrrlrlrlllrll part_lllrrrlrlrlllrlr

theorem part_lllrrrlrlrlllrrl : start.l.l.l.r.r.r.l.r.l.r.l.l.l.r.r.l.ok := by
  apply Work.checked _ 0x6b4d68
  decide +kernel

theorem part_lllrrrlrlrlllrrrl : start.l.l.l.r.r.r.l.r.l.r.l.l.l.r.r.r.l.ok := by
  apply Work.checked _ 0x75b0ee33983669acd86cccd69b363980e751b36b60359b26b6635b306ea0da5b36272d916e93a26ab664d68b5690e746cd1b63346b2d999b360d6b63607536636cd998767301acd9ce1b368d8357473306cd8b66c4d96c8b6696cd26cb5136656cca6ad46ad4d688366c6c9ce398d69ce0e711ad8d366d1a1b34d9b1ad23669b363641cccd663716cd0d99b1ce360e56b1accd06cb4d9626b366c36d0da6d0dd1c6cda0e9c69ce3436c71d361b349d8ec35a36646b4d6c364d6c9ad1a0d9731cb473363586cb668d68d69b1a6ccd0365b26cb6610dd867273ad36683b0e661b2cb65a691b58e4dad1c4da8e9ab1359a9b26b358d99b0d646cda9b11b6668d99b31b0e6ac0d5a6b4d610
  decide +kernel

theorem part_lllrrrlrlrlllrrrr : start.l.l.l.r.r.r.l.r.l.r.l.l.l.r.r.r.r.ok := by
  apply Work.checked _ 0x1b34d69a8d996cd8e436c6ad436b46d9b8c1b36364e66cc6b48738d99acd03c9c69ad6c4dc8e9c18d99a6ae1accd966b06cce668d6c4d9b1ce1ad8d9c1b3621b3635666ccd9c35906b66cd360ecd8d98371b1cd86cd27398cd69ad03b361d9b306b4d3659a81ad2d9b135c8d69ad0d9b16cd89b2d91cb64e5b20c396b631ae466b64da31b4d367331b2395b8a356b6389ab6641b5a26cd6362d6c6b61b13656ca366c71b3663686cb66c463667386ccd9c1b26ccd6c359ad8364738ae7186b371c35b136c6e1b636c1b348d9b196b4d72320e9ad910d9b1c6e3386b49b8d6c3c39c6cd86cd83999b53846b4e8d8d69ad46c368d367346ad961b8db06cd8d8d9cc6cd83566b2dc0d6c6b606b35860
  decide +kernel

theorem part_lllrrrlrlrlllrrr : start.l.l.l.r.r.r.l.r.l.r.l.l.l.r.r.r.ok :=
  Work.join start.l.l.l.r.r.r.l.r.l.r.l.l.l.r.r.r (by decide +kernel) part_lllrrrlrlrlllrrrl part_lllrrrlrlrlllrrrr

theorem part_lllrrrlrlrlllrr : start.l.l.l.r.r.r.l.r.l.r.l.l.l.r.r.ok :=
  Work.join start.l.l.l.r.r.r.l.r.l.r.l.l.l.r.r (by decide +kernel) part_lllrrrlrlrlllrrl part_lllrrrlrlrlllrrr

theorem part_lllrrrlrlrlllr : start.l.l.l.r.r.r.l.r.l.r.l.l.l.r.ok :=
  Work.join start.l.l.l.r.r.r.l.r.l.r.l.l.l.r (by decide +kernel) part_lllrrrlrlrlllrl part_lllrrrlrlrlllrr

theorem part_lllrrrlrlrlll : start.l.l.l.r.r.r.l.r.l.r.l.l.l.ok :=
  Work.join start.l.l.l.r.r.r.l.r.l.r.l.l.l (by decide +kernel) part_lllrrrlrlrllll part_lllrrrlrlrlllr

theorem part_lllrrrlrlrllrl : start.l.l.l.r.r.r.l.r.l.r.l.l.r.l.ok := by
  apply Work.checked _ 0x1b2d9365b22d5b26ad913356ca6b335a6c16b4b653666b4d826ad4365b346cb6685ab64db226cb91b3635a6c366c6b360cd9a6cd86cd366c18db45ba20ba6b645ba25aad94d99b342d6a9b2d9126d4d8b9935a3666cd86ad9a19ad98da31b2d904
  decide +kernel

theorem part_lllrrrlrlrllrrll : start.l.l.l.r.r.r.l.r.l.r.l.l.r.r.l.l.ok := by
  apply Work.checked _ 0x74e8
  decide +kernel

theorem part_lllrrrlrlrllrrlrl : start.l.l.l.r.r.r.l.r.l.r.l.l.r.r.l.r.l.ok := by
  apply Work.checked _ 0x1acd6353671a6ccd1ad23599acd6350d5acd346cd8d66c0d9acd86d1ba1b4e360d6b46c6ce1b363986b638d9d0e9b46c396c6cd81cae66365a6ce3906ad363569ad0d69ad1ad35a07334e668d64e71b1b31b3636706ad4d83569ab472cd968d81ccd36359b386b0d69ccd360d5b29ad2d9435a7334d86d686d4d5a80
  decide +kernel

theorem part_lllrrrlrlrllrrlrr : start.l.l.l.r.r.r.l.r.l.r.l.l.r.r.l.r.r.ok := by
  apply Work.checked _ 0x6ce3636c369b31b5a3686b34359ac6d8e398d9c7303656ca6b4d8d5a6c0d69b4e363686b59ac1b2d94d96b4c0d9b1acd86b4da6c1b86cd9b0dad0dc0d9b1ad8d9b06d366c36c1b38d8e5b06b4cd9b1b34359b1ad8d9b0366d1b1ad35a1b38d9b406cdb0dc3670d9b1b4e0d6c71b4da1b368d86ce3a70da6b01b2d9362d9b16cd89ad139c5b89b16cd62d9ac4d6886cd68db0e70d6738366c6d366c1b35a36c1b339c35b0399a73346d8d8d98d9b61b380d6996cb64d89ab535a365b26c41b3358d636a6d1a6d38d1ab43566c7336358d683744d66c733358d686ccd8d731ac1ba20
  decide +kernel

theorem part_lllrrrlrlrllrrlr : start.l.l.l.r.r.r.l.r.l.r.l.l.r.r.l.r.ok :=
  Work.join start.l.l.l.r.r.r.l.r.l.r.l.l.r.r.l.r (by decide +kernel) part_lllrrrlrlrllrrlrl part_lllrrrlrlrllrrlrr

theorem part_lllrrrlrlrllrrl : start.l.l.l.r.r.r.l.r.l.r.l.l.r.r.l.ok :=
  Work.join start.l.l.l.r.r.r.l.r.l.r.l.l.r.r.l (by decide +kernel) part_lllrrrlrlrllrrll part_lllrrrlrlrllrrlr

theorem part_lllrrrlrlrllrrrl : start.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.ok := by
  apply Work.checked _ 0x74e8
  decide +kernel

theorem part_lllrrrlrlrllrrrrll : start.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.r.l.l.ok := by
  apply Work.checked _ 0x6d3a6cc366c6cd8366c6d1ad8d9b036c66d36872e7035738cd9a730763c366c706ce370e569acd39c0e761d1b2d98d5ac0369ad86e1b89b35b436b46c1b3635b0e6369cc63c5b346d8e6d00d9ad16cda26b45acd8b59b1365b226ccad994d5a8d995b329aad40d9b1b1b4d6c1b366c36c1cb6366c1d3c366c70d6c71b4db037471ad35a1b2e701b8b4d9c730d9d1a6c9b39c3666c06cad94d68d997326b44d56a6b46ad4d680d9c6c73361ad1ad36c366c36b1b1ce0e666cc1acd8d68d99ce1cb61b33581ab94d95aca1accd636673872d86ccd0e669b1acd9c3668356ca6cad940
  decide +kernel

theorem part_lllrrrlrlrllrrrrlr : start.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.r.l.r.ok := by
  apply Work.checked _ 0x1b336c369c35b3836c6cd8c6cd335ad072d8d60e59ccd1b35b0e366366c6ce035a6c6ad4d86b4d68d5a9ad0399a73346b336b0db1c359b381ad3969ccd06b4cd69b0d69b1ad360366c6b34d61acd8dcc6c1b365b21acd8da6c36b4366cb640
  decide +kernel

theorem part_lllrrrlrlrllrrrrl : start.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.r.l.ok :=
  Work.join start.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.r.l (by decide +kernel) part_lllrrrlrlrllrrrrll part_lllrrrlrlrllrrrrlr

theorem part_lllrrrlrlrllrrrrrll : start.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.r.r.l.l.ok := by
  apply Work.checked _ 0x6cd8d366d18d5a8d996cd8c9ab650d9b469b4e346b46cd8d935a6ae61c8d95b30364e719ce31ab46b4d6cc34d6c9ad91a356a1ce33998d68d6c9b51a6d4d8d86ccd906e88
  decide +kernel

theorem part_lllrrrlrlrllrrrrrlr : start.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.r.r.l.r.ok := by
  apply Work.checked _ 0x6cd3670d69ab436c6e1cd8732d4d69b1cc8359ccd1b26ccd9c3669b38364366c6d26cd39b0d9ae186cd8e4d99ce361ad88366c6e1b38e6366c6ce073633666cd86ccd9b01ce398d6c369ab50d6b46c6d35b206ccd6738d836666cd8e4d9b1cd80d66cc6b626d8dc369b60d69aad00e5b266b53873a2e744d8db16cd689ad070da6b61b86ccd4d99b36073638d6c6ad81acd9b0d6d0d9b0db46c6cd81b63c358e65a9b32da43a731a6ad4d9b1b360366c7361ad8d9b06cd89ad8d9b0d9b4366c41b4e6a366c6d0d6c6c6b4db0371c73872d835a5b636c36c6d81b3b0d6c706d368dc35a6ccd0dc71ad35b201b8b64d8b66c5b3626d139d173a26b16cd62d9ac4e5a20
  decide +kernel

theorem part_lllrrrlrlrllrrrrrl : start.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.r.r.l.ok :=
  Work.join start.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.r.r.l (by decide +kernel) part_lllrrrlrlrllrrrrrll part_lllrrrlrlrllrrrrrlr

theorem part_lllrrrlrlrllrrrrrr : start.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.r.r.r.ok := by
  apply Work.checked _ 0x1b68e369b4366738369c6c73360dc6d86d872b535a66d381b35b0dc365a9b2d981cb935cc39c35b31b61ce0369b366c1b33686b3586da335b26b6435b1b36366c0db1c7387336035a572d9326ad4d8d96c9b10da6b1b5a361acc6d8e369b435a6b4d0da71b1cb606d38d8d9c730d69a6d686d68d86b366c06b4ae5c99356a6d1b2d93620d69b1b33663586b4d8d99b31ac1b86b4d8d96c9b0d9b1acd360dc0
  decide +kernel

theorem part_lllrrrlrlrllrrrrr : start.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.r.r.ok :=
  Work.join start.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.r.r (by decide +kernel) part_lllrrrlrlrllrrrrrl part_lllrrrlrlrllrrrrrr

theorem part_lllrrrlrlrllrrrr : start.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.r.ok :=
  Work.join start.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.r (by decide +kernel) part_lllrrrlrlrllrrrrl part_lllrrrlrlrllrrrrr

theorem part_lllrrrlrlrllrrr : start.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.ok :=
  Work.join start.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r (by decide +kernel) part_lllrrrlrlrllrrrl part_lllrrrlrlrllrrrr

theorem part_lllrrrlrlrllrr : start.l.l.l.r.r.r.l.r.l.r.l.l.r.r.ok :=
  Work.join start.l.l.l.r.r.r.l.r.l.r.l.l.r.r (by decide +kernel) part_lllrrrlrlrllrrl part_lllrrrlrlrllrrr

theorem part_lllrrrlrlrllr : start.l.l.l.r.r.r.l.r.l.r.l.l.r.ok :=
  Work.join start.l.l.l.r.r.r.l.r.l.r.l.l.r (by decide +kernel) part_lllrrrlrlrllrl part_lllrrrlrlrllrr

theorem part_lllrrrlrlrll : start.l.l.l.r.r.r.l.r.l.r.l.l.ok :=
  Work.join start.l.l.l.r.r.r.l.r.l.r.l.l (by decide +kernel) part_lllrrrlrlrlll part_lllrrrlrlrllr

theorem part_lllrrrlrlrlrll : start.l.l.l.r.r.r.l.r.l.r.l.r.l.l.ok := by
  apply Work.checked _ 0x6e5c972e48db2d90b72e4b97246d96c84
  decide +kernel

theorem part_lllrrrlrlrlrlrll : start.l.l.l.r.r.r.l.r.l.r.l.r.l.r.l.l.ok := by
  apply Work.checked _ 0x74d68
  decide +kernel

theorem part_lllrrrlrlrlrlrlrll : start.l.l.l.r.r.r.l.r.l.r.l.r.l.r.l.r.l.l.ok := by
  apply Work.checked _ 0x738d9ac366c3671b366c61b4e6c0e669b4cd8366b0d59c6d36873d0e70766c3b360d9ac6cd86cd34d9b039b1cd581ad38da70d5aa6c6b581b358359cb16cd89acd668d672c39b1b3581b619ccce662d66b1359a9b36351cb3961b358d66b0366b430
  decide +kernel

theorem part_lllrrrlrlrlrlrlrlr : start.l.l.l.r.r.r.l.r.l.r.l.r.l.r.l.r.l.r.ok := by
  apply Work.checked _ 0x1b363366c6e0d9a4d9b1b361ad8d873368d88d66cc71b26cada4d9b1b239c4359ace86b3335c726c60db1b1ac6cb366c61ad8cd969b36306cd8d366c6cd835a6b4366c6cd86b6366c1ad35a06b335636738c6a6cd8cd9b1b60d40d7266d31b2d93a396c9c0d9b0d6c6cc6b46cb5a3626b4cd6c646cb64d9b1b360e71356c9b35a1b21ab4e355a8d96c731ac66ccd8d98d8c1b2d66ccd9835acd6c0d69b361b3686b4d686d8e369b40e766c1b3635b0e66c3536c6c6c6a06cb64e356a6c365b26c6cd8b66c4da06d839672972ce589b362d35a6b468e56a366969b4cb472b941b19cb4e68b999cc935a6b46c6d36361ab91ad358d359ad1a39672c0dd08
  decide +kernel

theorem part_lllrrrlrlrlrlrlrl : start.l.l.l.r.r.r.l.r.l.r.l.r.l.r.l.r.l.ok :=
  Work.join start.l.l.l.r.r.r.l.r.l.r.l.r.l.r.l.r.l (by decide +kernel) part_lllrrrlrlrlrlrlrll part_lllrrrlrlrlrlrlrlr

theorem part_lllrrrlrlrlrlrlrr : start.l.l.l.r.r.r.l.r.l.r.l.r.l.r.l.r.r.ok := by
  apply Work.checked _ 0x1d4ccda9b462d6c5b2356b49b36359b311cb4ea6721acd663967330359d2e436ca6d19b658db096b4d9b0b51b366c6cd835a6cd84d9b1b361b63661ad366239726d636435a746b4e1ce3366c606cb6935c96b530399ce0db1c63a71ce35b0d9b06b586d93a39c6cd8738dc0e969b4ce981ce39c1cb6c360
  decide +kernel

theorem part_lllrrrlrlrlrlrlr : start.l.l.l.r.r.r.l.r.l.r.l.r.l.r.l.r.ok :=
  Work.join start.l.l.l.r.r.r.l.r.l.r.l.r.l.r.l.r (by decide +kernel) part_lllrrrlrlrlrlrlrl part_lllrrrlrlrlrlrlrr

theorem part_lllrrrlrlrlrlrl : start.l.l.l.r.r.r.l.r.l.r.l.r.l.r.l.ok :=
  Work.join start.l.l.l.r.r.r.l.r.l.r.l.r.l.r.l (by decide +kernel) part_lllrrrlrlrlrlrll part_lllrrrlrlrlrlrlr

theorem part_lllrrrlrlrlrlrr : start.l.l.l.r.r.r.l.r.l.r.l.r.l.r.r.ok := by
  apply Work.checked _ 0x6d2d68d9ac6d1b360e39672c5b4b91ab36666359cb0d9ac6b581b60e5c8d9b0e71ce38674e366c70d872e61ae4d8366c6b51b636c1b335b1c356b835a6b606b61c9b34d9ccc6c8d966cd334366b1acd58359b31ad86ce38d9b0d673306b358db0d5a738c6cda06b33566399b340e59b4e390d9b06d4b64d5a9b46b53a0ccd5cb16ad49b2cd9b168d5ca359b4b1ab941c61b3638e6b46c38d9cd8786b635b0d9b06b60e5a6d33919b4b668d6b1ad46e360d835ad872e40dd0
  decide +kernel

theorem part_lllrrrlrlrlrlr : start.l.l.l.r.r.r.l.r.l.r.l.r.l.r.ok :=
  Work.join start.l.l.l.r.r.r.l.r.l.r.l.r.l.r (by decide +kernel) part_lllrrrlrlrlrlrl part_lllrrrlrlrlrlrr

theorem part_lllrrrlrlrlrl : start.l.l.l.r.r.r.l.r.l.r.l.r.l.ok :=
  Work.join start.l.l.l.r.r.r.l.r.l.r.l.r.l (by decide +kernel) part_lllrrrlrlrlrll part_lllrrrlrlrlrlr

theorem part_lllrrrlrlrlrrl : start.l.l.l.r.r.r.l.r.l.r.l.r.r.l.ok := by
  apply Work.checked _ 0x1e5572b948b6b9544
  decide +kernel

theorem part_lllrrrlrlrlrrrll : start.l.l.l.r.r.r.l.r.l.r.l.r.r.r.l.l.ok := by
  apply Work.checked _ 0x6c
  decide +kernel

theorem part_lllrrrlrlrlrrrlrll : start.l.l.l.r.r.r.l.r.l.r.l.r.r.r.l.r.l.l.ok := by
  apply Work.checked _ 0x6cd8d9b0d6c6cd835b26b644da6b61b61ab5356a8365ad26ccd9a1b26ad935ac390d9ac6cd86cd8d9b072d3667309b36366c35b1ad8365b31b2d9846cb93666cc362d96b49b33661b10d9ad86d86ad4d99b341b638da6b41b3668db0d936c71ce06b635b0d68d996cc9b32d990d9b61b1ab53666a0d9b1b361ad366c1ce26b366c366c39c40d6a5ad4c6cb64ce717389b04db1c7361cb61b4e34e586d35b0da35a9ad913719b4da0d5b26cd686c9b4d8d906d366b436c6c396c70da66b4d686b4d366b606d8e366d0e5b01ad2d5a98e5a66e2d93608e5c972b949ce2d9358da6b51a6d368d1ab41c5ab4b95ca4d969b1ce34d98d5a8390
  decide +kernel

theorem part_lllrrrlrlrlrrrlrlr : start.l.l.l.r.r.r.l.r.l.r.l.r.r.r.l.r.l.r.ok := by
  apply Work.checked _ 0x733638d99a366b61b61b4da86d33706d4da8d39c60d9b61cc6ac6d8ce70da6d683666c6b0365ac9b2d691399a6c72e3670d661acd6369c6c6d81ab653656ca0d96ad26b34d969ac1a6cb593666cd0d0
  decide +kernel

theorem part_lllrrrlrlrlrrrlrl : start.l.l.l.r.r.r.l.r.l.r.l.r.r.r.l.r.l.ok :=
  Work.join start.l.l.l.r.r.r.l.r.l.r.l.r.r.r.l.r.l (by decide +kernel) part_lllrrrlrlrlrrrlrll part_lllrrrlrlrlrrrlrlr

theorem part_lllrrrlrlrlrrrlrr : start.l.l.l.r.r.r.l.r.l.r.l.r.r.r.l.r.r.ok := by
  apply Work.checked _ 0x1b5b234db18b6cb91c5b56c8c936a6d1a733872e46ccd98d69b360d935ac6d86c8e57283744d9996da34d9a26e6358d9c6c6b1cb506e88e5728dad16c9b596ca3645d68e8cdcb91b8626b33664d9ac6cd68369ad43666cc6b6366c1b4d6839c75a8e0d996d26cda3646cd626b3364d9ac6cd68369ad11cb93ad172074d96c871b56c8d936d1b22db2d91b85b56c8d89366b86d86cd686ce39c1da337186ce36635b1b360da6d1366b61ba1b3688eb51a6d68d03c9b2d690e1cae50
  decide +kernel

theorem part_lllrrrlrlrlrrrlr : start.l.l.l.r.r.r.l.r.l.r.l.r.r.r.l.r.ok :=
  Work.join start.l.l.l.r.r.r.l.r.l.r.l.r.r.r.l.r (by decide +kernel) part_lllrrrlrlrlrrrlrl part_lllrrrlrlrlrrrlrr

theorem part_lllrrrlrlrlrrrl : start.l.l.l.r.r.r.l.r.l.r.l.r.r.r.l.ok :=
  Work.join start.l.l.l.r.r.r.l.r.l.r.l.r.r.r.l (by decide +kernel) part_lllrrrlrlrlrrrll part_lllrrrlrlrlrrrlr

theorem part_lllrrrlrlrlrrrrl : start.l.l.l.r.r.r.l.r.l.r.l.r.r.r.r.l.ok := by
  apply Work.checked _ 0x1c
  decide +kernel

theorem part_lllrrrlrlrlrrrrrll : start.l.l.l.r.r.r.l.r.l.r.l.r.r.r.r.r.l.l.ok := by
  apply Work.checked _ 0x6cd8cb59ccd1b44d95b3632365b36386cb5a46359b31b49ce36366c738366b11b3632d69ccd86c86b4cb59b31b48da65b36388359b4ba44d9c731b3636706cd626cd6366d0d9b1b360d69ae446b4e5a38b65c9b2d986c46b399a368e3671cc6cd8d9c1b35870d9b1c5ad399a3621b36366c35b1b360e5a6cb984d6c6cd86cda1b2b664d996cc83667386ccd9b06c9b3366c359b360d90e71b1b3639c1b3589b36366c35b1b60e669b339846b399a370b66c7386cd8d9b073881ad2d69396c99b2dc4c2356a5ad49cad9b135a356cb1ad4199cae52e5729366c6738c6b46e2cda6d1a356a0c8
  decide +kernel

theorem part_lllrrrlrlrlrrrrrlr : start.l.l.l.r.r.r.l.r.l.r.l.r.r.r.r.r.l.r.ok := by
  apply Work.checked _ 0x7339366730d93671b386cd8d9b06c8dc56cda30d69ccd1b26ce398d9b1b3835b11b4ad9ac643671b386cd9b06d36a1b366c36c369ad41b4da34da6d1a1ccd8d9c73835b1366c6cd86b6366c1ab535728366b469cb9365b30d035c9b2da44d9a6cd86cd9b06cda1b5a38e7074da339c61b36366c366c6cd8369ad1366c6cd86b4d9b074da235c9ae465ad935b2341b638e74396c369c67330d6c6cd86b686ad94d99b286cda38d6a6b641ad98d6c8d35a9b46c072da4d96b488d5a96b929ad35a3656ca6b419ab4b56a4d69ac6cb64d6830
  decide +kernel

theorem part_lllrrrlrlrlrrrrrl : start.l.l.l.r.r.r.l.r.l.r.l.r.r.r.r.r.l.ok :=
  Work.join start.l.l.l.r.r.r.l.r.l.r.l.r.r.r.r.r.l (by decide +kernel) part_lllrrrlrlrlrrrrrll part_lllrrrlrlrlrrrrrlr

theorem part_lllrrrlrlrlrrrrrr : start.l.l.l.r.r.r.l.r.l.r.l.r.r.r.r.r.r.ok := by
  apply Work.checked _ 0x72b968b95cb135a6b471cb53666cc37072b91ad8b4d5a73351c8d5ca0d8e3ad469b5a345d4e33ad1c49b2d64d9a6cd8370d5b31ad9a1b0e5c8e5729b368da6c1b89b335a6366c6cd6836472ce606c70e5728d5cb16b9626cb366c5a35728d5b2c6b506c67333ad1c62e59ccc4d5a6cb51ad86cae5359b473235a6ad072ce5c1b34cd359b319b48e59cb40dad0ec1cae50
  decide +kernel

theorem part_lllrrrlrlrlrrrrr : start.l.l.l.r.r.r.l.r.l.r.l.r.r.r.r.r.ok :=
  Work.join start.l.l.l.r.r.r.l.r.l.r.l.r.r.r.r.r (by decide +kernel) part_lllrrrlrlrlrrrrrl part_lllrrrlrlrlrrrrrr

theorem part_lllrrrlrlrlrrrr : start.l.l.l.r.r.r.l.r.l.r.l.r.r.r.r.ok :=
  Work.join start.l.l.l.r.r.r.l.r.l.r.l.r.r.r.r (by decide +kernel) part_lllrrrlrlrlrrrrl part_lllrrrlrlrlrrrrr

theorem part_lllrrrlrlrlrrr : start.l.l.l.r.r.r.l.r.l.r.l.r.r.r.ok :=
  Work.join start.l.l.l.r.r.r.l.r.l.r.l.r.r.r (by decide +kernel) part_lllrrrlrlrlrrrl part_lllrrrlrlrlrrrr

theorem part_lllrrrlrlrlrr : start.l.l.l.r.r.r.l.r.l.r.l.r.r.ok :=
  Work.join start.l.l.l.r.r.r.l.r.l.r.l.r.r (by decide +kernel) part_lllrrrlrlrlrrl part_lllrrrlrlrlrrr

theorem part_lllrrrlrlrlr : start.l.l.l.r.r.r.l.r.l.r.l.r.ok :=
  Work.join start.l.l.l.r.r.r.l.r.l.r.l.r (by decide +kernel) part_lllrrrlrlrlrl part_lllrrrlrlrlrr

theorem part_lllrrrlrlrl : start.l.l.l.r.r.r.l.r.l.r.l.ok :=
  Work.join start.l.l.l.r.r.r.l.r.l.r.l (by decide +kernel) part_lllrrrlrlrll part_lllrrrlrlrlr
